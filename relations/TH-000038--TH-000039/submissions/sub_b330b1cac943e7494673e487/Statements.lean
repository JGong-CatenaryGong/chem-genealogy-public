/-
ChemLean relation package — Statements layer.

Main declaration `ChemRelation.Result`.  The relation is a proved
**distinguishability** in the physically admissible region, together with the
exact conditional algebraic composition that would identify the two affine
responses outside that region.

Substance:
* `left_affine` and `right_gap_affine` put both artifacts in the shared kernel
  `AffineResponse` normal form.
* `conditional_agreement` proves the conditional composition: if the two affine
  parameters match (`K_SV = -2*lam`, `1 = lam+e00`), the Stern–Volmer ratio and
  the Stokes vertical gap agree at every `q`.
* `no_function_agreement_of_pos` proves that in the physical region
  (`0 < k0`, `0 < kq`, `0 < lam`) no `e00` makes them identical as functions:
  the left slope is positive and the right slope is negative.
* `at_most_one_agreement` strengthens this to at most one crossing point.
* `witness_physical` is a concrete non-empty witness.

Closed proof terms only; imports are minimal tactic modules, not the full `Mathlib` umbrella.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

/-! ## 1. Both interfaces in the shared affine normal form -/

/-- Left endpoint: the Stern–Volmer ratio is the affine response
`q ↦ 1 + K_SV*q`. -/
theorem left_affine (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    SternVolmer.sternVolmerRatio k0 kq q
      = 1 + SternVolmer.sternVolmerConstant k0 kq * q :=
  SternVolmer.sternVolmer_ratio_eq k0 kq q hk0

/-- Right endpoint: the vertical gap is the affine response
`q ↦ (lam+e00) + (-2*lam)*q`. -/
theorem right_gap_affine (lam e00 q : ℝ) :
    StokesShift.verticalGap (StokesShift.groundSurface lam)
        (StokesShift.excitedSurface lam e00) q
      = (lam + e00) + (-2 * lam) * q := by
  rw [stokesGap_eq_response]
  unfold stokesGapResponse AffineResponse.response
  ring

/-- The right card's primary scalar, the Stokes shift, is the negative of the
vertical-gap slope: `stokesShift = 2*lam = -(-2*lam)`. -/
theorem stokesShift_eq_neg_gap_slope (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = - (stokesGapResponse lam e00).slope := by
  rw [StokesShift.stokes_shift_eq_two_lambda]
  unfold stokesGapResponse
  ring

/-! ## 2. Conditional algebraic composition -/

/-- **Conditional composition.**  If the affine parameters are aligned,
`K_SV = -2*lam` and `1 = lam+e00`, then the Stern–Volmer ratio and the Stokes
vertical gap coincide at every common real argument `q`.  The left-hand identity
needs `k0 ≠ 0`; the bridge premises themselves do not imply it. -/
theorem conditional_agreement (k0 kq lam e00 : ℝ) (hk0 : k0 ≠ 0)
    (h : SameAffineParameters k0 kq lam e00) (q : ℝ) :
    SternVolmer.sternVolmerRatio k0 kq q
      = StokesShift.verticalGap (StokesShift.groundSurface lam)
          (StokesShift.excitedSurface lam e00) q := by
  rw [left_affine k0 kq q hk0, right_gap_affine]
  rcases h with ⟨hslope, hint⟩
  rw [hslope, ← hint]

/-- **Conditional result-level identity.**  Under the slope bridge
`K_SV = -2*lam`, the right card's Stokes shift and the left card's Stern–Volmer
constant satisfy `stokesShift = -K_SV`.  This is the exact algebraic relation
between the two card-level scalars; it is conditional and, under physical
positivity, impossible. -/
theorem conditional_shift_eq_neg_constant (k0 kq lam e00 : ℝ)
    (h : SameAffineParameters k0 kq lam e00) :
    StokesShift.stokesShift lam e00 = - SternVolmer.sternVolmerConstant k0 kq := by
  rw [StokesShift.stokes_shift_eq_two_lambda]
  rcases h with ⟨hslope, _⟩
  rw [hslope]
  ring

/-! ## 3. Distinguishability in the physical region -/

/-- Difference of the two affine responses. -/
noncomputable def gapDifference (k0 kq lam e00 q : ℝ) : ℝ :=
  SternVolmer.sternVolmerRatio k0 kq q
    - StokesShift.verticalGap (StokesShift.groundSurface lam)
        (StokesShift.excitedSurface lam e00) q

/-- In the physical region the difference is strictly increasing in `q`: its
slope is `K_SV + 2*lam > 0`. -/
theorem gapDifference_strictMono (k0 kq lam e00 : ℝ)
    (hk0 : 0 < k0) (hkq : 0 < kq) (hlam : 0 < lam) :
    StrictMono (gapDifference k0 kq lam e00) := by
  intro q1 q2 h12
  have hk0ne : k0 ≠ 0 := ne_of_gt hk0
  have hKpos : 0 < SternVolmer.sternVolmerConstant k0 kq :=
    div_pos hkq hk0
  have hslope : 0 < SternVolmer.sternVolmerConstant k0 kq + 2 * lam := by
    linarith
  have hq : 0 < q2 - q1 := sub_pos.mpr h12
  have hprod :
      0 < (SternVolmer.sternVolmerConstant k0 kq + 2 * lam) * (q2 - q1) :=
    mul_pos hslope hq
  have hdiff :
      gapDifference k0 kq lam e00 q2 - gapDifference k0 kq lam e00 q1
        = (SternVolmer.sternVolmerConstant k0 kq + 2 * lam) * (q2 - q1) := by
    unfold gapDifference
    rw [left_affine k0 kq q2 hk0ne, left_affine k0 kq q1 hk0ne]
    rw [right_gap_affine, right_gap_affine]
    ring
  change gapDifference k0 kq lam e00 q1 < gapDifference k0 kq lam e00 q2
  linarith

/-- **No functional agreement in the physical region.**  With positive rate
constants and positive curvature, no `e00` makes the Stern–Volmer ratio and the
Stokes vertical gap the same function of `q`. -/
theorem no_function_agreement_of_pos (k0 kq lam e00 : ℝ)
    (hk0 : 0 < k0) (hkq : 0 < kq) (hlam : 0 < lam) :
    ¬ ∀ q : ℝ,
      SternVolmer.sternVolmerRatio k0 kq q
        = StokesShift.verticalGap (StokesShift.groundSurface lam)
            (StokesShift.excitedSurface lam e00) q := by
  intro h
  have h0 := h 0
  have h1 := h 1
  rw [left_affine k0 kq 0 (ne_of_gt hk0), right_gap_affine] at h0
  rw [left_affine k0 kq 1 (ne_of_gt hk0), right_gap_affine] at h1
  have hK : SternVolmer.sternVolmerConstant k0 kq = -2 * lam := by
    linarith
  have hKpos : 0 < SternVolmer.sternVolmerConstant k0 kq :=
    div_pos hkq hk0
  linarith

/-- The two responses agree at at most one common argument in the physical
region; they cannot agree on two distinct arguments. -/
theorem at_most_one_agreement (k0 kq lam e00 : ℝ)
    (hk0 : 0 < k0) (hkq : 0 < kq) (hlam : 0 < lam)
    {q1 q2 : ℝ} (hne : q1 ≠ q2) :
    ¬ (SternVolmer.sternVolmerRatio k0 kq q1
          = StokesShift.verticalGap (StokesShift.groundSurface lam)
              (StokesShift.excitedSurface lam e00) q1 ∧
        SternVolmer.sternVolmerRatio k0 kq q2
          = StokesShift.verticalGap (StokesShift.groundSurface lam)
              (StokesShift.excitedSurface lam e00) q2) := by
  rintro ⟨e1, e2⟩
  have hz1 : gapDifference k0 kq lam e00 q1 = 0 := by
    unfold gapDifference
    rw [e1]
    ring
  have hz2 : gapDifference k0 kq lam e00 q2 = 0 := by
    unfold gapDifference
    rw [e2]
    ring
  have hs := gapDifference_strictMono k0 kq lam e00 hk0 hkq hlam
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hs hlt
    rw [hz1, hz2] at h
    exact lt_irrefl 0 h
  · have h := hs hgt
    rw [hz1, hz2] at h
    exact lt_irrefl 0 h

/-! ## 4. Concrete non-empty witness -/

/-- Concrete witness.  Take `k0 = 2`, `kq = 4` (so `K_SV = 2`), `lam = 1`,
`e00 = 0`.  At `q = 0` both responses equal `1`; at `q = 1` the Stern–Volmer
ratio is `3` while the vertical gap is `-1`, so the functions are distinct.
The parameters satisfy every positivity premise. -/
theorem witness_physical :
    0 < (2 : ℝ) ∧ 0 < (4 : ℝ) ∧ 0 < (1 : ℝ) ∧
    SternVolmer.sternVolmerRatio 2 4 0
      = StokesShift.verticalGap (StokesShift.groundSurface 1)
          (StokesShift.excitedSurface 1 0) 0 ∧
    SternVolmer.sternVolmerRatio 2 4 1
      ≠ StokesShift.verticalGap (StokesShift.groundSurface 1)
          (StokesShift.excitedSurface 1 0) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [left_affine 2 4 0 (by norm_num), right_gap_affine]
    norm_num [SternVolmer.sternVolmerConstant]
  · rw [left_affine 2 4 1 (by norm_num), right_gap_affine]
    norm_num [SternVolmer.sternVolmerConstant]

/-- The conditional bridge is non-vacuous as an algebraic statement: there are
parameters satisfying `SameAffineParameters` (outside the physical positivity
region, since the slope is negative). -/
theorem conditional_bridge_inhabited :
    SameAffineParameters 1 (-2) 1 0 := by
  unfold SameAffineParameters SternVolmer.sternVolmerConstant
  norm_num

/-! ## 5. Main relation declaration -/

/-- **Main relation result.**

1. Both accepted interfaces are affine responses in the shared kernel
   `AffineResponse`: the Stern–Volmer ratio `1 + K_SV*q` and the Stokes vertical
   gap `(lam+e00) - 2*lam*q`.
2. The conditional composition holds: under the explicit bridge premises
   `K_SV = -2*lam` and `1 = lam+e00`, the two responses agree at every `q`.
3. In the physical positivity region `0 < k0`, `0 < kq`, `0 < lam`, no `e00`
   makes them the same function, and they agree at at most one `q`.
4. A concrete witness with `k0=2, kq=4, lam=1, e00=0` shows they agree at `q=0`
   and differ at `q=1`.

This is a proved `distinguishability`, not a model or result equivalence: the
only exact agreement is the conditional algebraic composition whose slope
premise is incompatible with physical positivity. -/
theorem Result :
    (∀ (k0 kq q : ℝ), k0 ≠ 0 →
      SternVolmer.sternVolmerRatio k0 kq q
        = 1 + SternVolmer.sternVolmerConstant k0 kq * q) ∧
    (∀ (lam e00 q : ℝ),
      StokesShift.verticalGap (StokesShift.groundSurface lam)
          (StokesShift.excitedSurface lam e00) q
        = (lam + e00) + (-2 * lam) * q) ∧
    (∀ (lam e00 : ℝ),
      StokesShift.stokesShift lam e00 = - (stokesGapResponse lam e00).slope) ∧
    (∀ (k0 kq lam e00 : ℝ), k0 ≠ 0 →
      SameAffineParameters k0 kq lam e00 →
      ∀ q : ℝ,
        SternVolmer.sternVolmerRatio k0 kq q
          = StokesShift.verticalGap (StokesShift.groundSurface lam)
              (StokesShift.excitedSurface lam e00) q) ∧
    (∀ (k0 kq lam e00 : ℝ), SameAffineParameters k0 kq lam e00 →
      StokesShift.stokesShift lam e00
        = - SternVolmer.sternVolmerConstant k0 kq) ∧
    (∀ (k0 kq lam e00 : ℝ), 0 < k0 → 0 < kq → 0 < lam →
      ¬ ∀ q : ℝ,
        SternVolmer.sternVolmerRatio k0 kq q
          = StokesShift.verticalGap (StokesShift.groundSurface lam)
              (StokesShift.excitedSurface lam e00) q) ∧
    (∀ (k0 kq lam e00 : ℝ), 0 < k0 → 0 < kq → 0 < lam →
      ∀ {q1 q2 : ℝ}, q1 ≠ q2 →
        ¬ (SternVolmer.sternVolmerRatio k0 kq q1
              = StokesShift.verticalGap (StokesShift.groundSurface lam)
                  (StokesShift.excitedSurface lam e00) q1 ∧
            SternVolmer.sternVolmerRatio k0 kq q2
              = StokesShift.verticalGap (StokesShift.groundSurface lam)
                  (StokesShift.excitedSurface lam e00) q2)) ∧
    (∃ (k0 kq lam e00 q : ℝ), 0 < k0 ∧ 0 < kq ∧ 0 < lam ∧
      SternVolmer.sternVolmerRatio k0 kq q
        ≠ StokesShift.verticalGap (StokesShift.groundSurface lam)
            (StokesShift.excitedSurface lam e00) q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k0 kq q hk0
    exact left_affine k0 kq q hk0
  · intro lam e00 q
    exact right_gap_affine lam e00 q
  · intro lam e00
    exact stokesShift_eq_neg_gap_slope lam e00
  · intro k0 kq lam e00 hk0 h q
    exact conditional_agreement k0 kq lam e00 hk0 h q
  · intro k0 kq lam e00 h
    exact conditional_shift_eq_neg_constant k0 kq lam e00 h
  · intro k0 kq lam e00 hk0 hkq hlam
    exact no_function_agreement_of_pos k0 kq lam e00 hk0 hkq hlam
  · intro k0 kq lam e00 hk0 hkq hlam q1 q2 hne
    exact at_most_one_agreement k0 kq lam e00 hk0 hkq hlam hne
  · refine ⟨2, 4, 1, 0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [left_affine 2 4 1 (by norm_num), right_gap_affine]
    norm_num [SternVolmer.sternVolmerConstant]

end ChemRelation
