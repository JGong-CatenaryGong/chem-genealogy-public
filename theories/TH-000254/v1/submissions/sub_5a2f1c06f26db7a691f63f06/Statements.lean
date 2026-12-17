import Definitions
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Morphology-resolved emission-yield response: statements and proofs (TH-000254)

The theory card states an exact sign criterion for the change of the emission
yield between the reference environment `ref` and the aggregated environment
`agg`.  For each morphology `m` the card prescribes rates
`k_{r,m,s} > 0`, `k_{nr,m,s} ≥ 0` in one common inverse-time unit, defines
`Φ_{m,s} = k_{r,m,s}/(k_{r,m,s}+k_{nr,m,s})` and
`Δ_m = Φ_{m,agg} - Φ_{m,ref}`, and asserts the equivalences

* `Δ_m > 0  ↔ k_{r,m,agg} k_{nr,m,ref} > k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m = 0  ↔ k_{r,m,agg} k_{nr,m,ref} = k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m < 0  ↔ k_{r,m,agg} k_{nr,m,ref} < k_{r,m,ref} k_{nr,m,agg}`.

The main theorem `AIEMORPH.response_sign_criterion` proves exactly these three
equivalences for an arbitrary rate family and morphology.  Clearing the two
positive denominators gives the algebraic identity
`Δ_m = D_m / ((k_r,agg + k_nr,agg)(k_r,ref + k_nr,ref))` with the signed
discriminant `D_m = k_{r,m,agg} k_{nr,m,ref} - k_{r,m,ref} k_{nr,m,agg}`; the
sign of the denominator is positive, so the sign of `Δ_m` equals the sign of
`D_m`.  This identity is the formal content of the card's statement that the
two rate contributions are separated by the discriminant.

The card's qualitative corollary that a morphology can switch the sign of the
aggregation response by changing either the radiative or the nonradiative
channel is formalized as `AIEMORPH.channel_sign_switch`, an existential
statement; the parametric versions in
`AIEMORPH.channel_sign_switch_of_positive_reference` show the two one-channel
directions separately.  The boundary result
`AIEMORPH.response_nonpos_of_zero_reference_nonradiative` records that a
positive response is impossible when the reference nonradiative rate is zero,
where the reference yield already equals one.

No universal ordering of crystalline, amorphous, defect-rich, or
surface-dominated forms is asserted anywhere in this file.  The rates are
primitive inputs; changes of absorption, excited-state populations,
measurement gains, species identity, and individual nonradiative pathways are
outside the model.  These exclusions are recorded in `report.json`.
-/

namespace AIEMORPH

noncomputable section

/-! ## Denominator clearing and the sign criterion -/

/-- Clearing the two positive denominators: the response equals the signed
discriminant divided by the product of the two positive denominator sums. -/
theorem delta_eq_discriminant_div (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d) :
    delta a b c d = discriminant a b c d / ((a + b) * (c + d)) := by
  have h1 : a + b ≠ 0 := (add_pos_of_pos_of_nonneg ha hb).ne'
  have h2 : c + d ≠ 0 := (add_pos_of_pos_of_nonneg hc hd).ne'
  simp only [delta, phi, discriminant]
  field_simp
  ring

/-- The exact sign criterion for one morphology with rates `a, b` in the
aggregated environment and `c, d` in the reference environment.  The positive
denominators let the sign of `Δ` be read from the discriminant product
comparison. -/
theorem response_sign_of_rates (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d) :
    (0 < delta a b c d ↔ c * b < a * d) ∧
    (delta a b c d = 0 ↔ a * d = c * b) ∧
    (delta a b c d < 0 ↔ a * d < c * b) := by
  have h1 : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have h2 : 0 < c + d := add_pos_of_pos_of_nonneg hc hd
  have hP : 0 < (a + b) * (c + d) := mul_pos h1 h2
  have hΔ := delta_eq_discriminant_div a b c d ha hb hc hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hΔ, div_pos_iff_of_pos_right hP]
    exact sub_pos
  · rw [hΔ, div_eq_zero_iff]
    simp only [hP.ne', or_false]
    exact sub_eq_zero
  · rw [hΔ, div_neg_iff]
    constructor
    · rintro (⟨hDpos, hPneg⟩ | ⟨hDneg, _⟩)
      · exact absurd hP (not_lt_of_gt hPneg)
      · exact sub_neg.mp hDneg
    · intro h
      exact Or.inr ⟨sub_neg.mpr h, hP⟩

/-- The exact sign criterion of the theory card, formulated for an arbitrary
morphology-indexed rate family and for every morphology `m`. -/
theorem response_sign_criterion {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    (0 < responseAt kr knr m ↔
        kr m Env.agg * knr m Env.ref > kr m Env.ref * knr m Env.agg) ∧
    (responseAt kr knr m = 0 ↔
        kr m Env.agg * knr m Env.ref = kr m Env.ref * knr m Env.agg) ∧
    (responseAt kr knr m < 0 ↔
        kr m Env.agg * knr m Env.ref < kr m Env.ref * knr m Env.agg) := by
  have h := response_sign_of_rates (kr m Env.agg) (knr m Env.agg)
    (kr m Env.ref) (knr m Env.ref) (hkr m Env.agg) (hknr m Env.agg)
    (hkr m Env.ref) (hknr m Env.ref)
  simpa [responseAt, delta] using h

/-- The same exact sign criterion written with the signed discriminant
`D_m = k_{r,m,agg} k_{nr,m,ref} - k_{r,m,ref} k_{nr,m,agg}`. -/
theorem discriminant_sign_criterion {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    (0 < responseAt kr knr m ↔ 0 < discriminantAt kr knr m) ∧
    (responseAt kr knr m = 0 ↔ discriminantAt kr knr m = 0) ∧
    (responseAt kr knr m < 0 ↔ discriminantAt kr knr m < 0) := by
  have h := response_sign_criterion kr knr hkr hknr m
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp only [discriminantAt, discriminant]
    exact sub_pos.symm
  · rw [h.2.1]
    simp only [discriminantAt, discriminant]
    exact sub_eq_zero.symm
  · rw [h.2.2]
    simp only [discriminantAt, discriminant]
    exact sub_neg.symm

/-- The morphology-resolved response is the signed discriminant divided by the
product of the two positive denominator sums.  Thus all rate-channel
information relevant to the sign is contained in `D_m`, while the two
denominators only contribute a strictly positive factor. -/
theorem responseAt_eq_discriminantAt_div {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    responseAt kr knr m =
      discriminantAt kr knr m /
        ((kr m Env.agg + knr m Env.agg) * (kr m Env.ref + knr m Env.ref)) :=
  delta_eq_discriminant_div (kr m Env.agg) (knr m Env.agg) (kr m Env.ref)
    (knr m Env.ref) (hkr m Env.agg) (hknr m Env.agg) (hkr m Env.ref)
    (hknr m Env.ref)

/-! ## Channel monotonicity and sign switching -/

/-- With the other rates fixed, the yield is strictly increasing in the
radiative rate whenever the nonradiative rate is positive. -/
theorem phi_strictMono_kr {kr₁ kr₂ knr : ℝ} (hkr₁ : 0 < kr₁) (h : kr₁ < kr₂)
    (hknr : 0 < knr) : phi kr₁ knr < phi kr₂ knr := by
  have hden₁ : 0 < kr₁ + knr := add_pos hkr₁ hknr
  have hden₂ : 0 < kr₂ + knr := add_pos (lt_trans hkr₁ h) hknr
  unfold phi
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith [mul_lt_mul_of_pos_left h hknr]

/-- With the other rates fixed, the yield is strictly decreasing in the total
nonradiative rate whenever the radiative rate is positive. -/
theorem phi_strictAnti_knr {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 ≤ knr₁)
    (h : knr₁ < knr₂) : phi kr knr₂ < phi kr knr₁ := by
  have hknr₂ : 0 ≤ knr₂ := le_of_lt (lt_of_le_of_lt hknr₁ h)
  have hden₁ : 0 < kr + knr₁ := add_pos_of_pos_of_nonneg hkr hknr₁
  have hden₂ : 0 < kr + knr₂ := add_pos_of_pos_of_nonneg hkr hknr₂
  unfold phi
  rw [div_lt_div_iff₀ hden₂ hden₁]
  nlinarith [mul_lt_mul_of_pos_left h hkr]

/-- Changing only the aggregation radiative rate upward from a positive
reference state can make the aggregation response strictly positive. -/
theorem sign_switch_radiative {krRef knrRef : ℝ} (hkr : 0 < krRef)
    (hknr : 0 < knrRef) :
    ∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef := by
  refine ⟨krRef + 1, by linarith, ?_⟩
  have hphi : phi krRef knrRef < phi (krRef + 1) knrRef :=
    phi_strictMono_kr hkr (by linarith) hknr
  have hΔ : delta (krRef + 1) knrRef krRef knrRef =
      phi (krRef + 1) knrRef - phi krRef knrRef := rfl
  rw [hΔ]
  linarith

/-- Changing only the aggregation nonradiative rate upward from a reference
state with nonnegative nonradiative rate can make the aggregation response
strictly negative. -/
theorem sign_switch_nonradiative {krRef knrRef : ℝ} (hkr : 0 < krRef)
    (hknr : 0 ≤ knrRef) :
    ∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0 := by
  refine ⟨knrRef + 1, by linarith, ?_⟩
  have hphi : phi krRef (knrRef + 1) < phi krRef knrRef :=
    phi_strictAnti_knr hkr hknr (by linarith)
  have hΔ : delta krRef (knrRef + 1) krRef knrRef =
      phi krRef (knrRef + 1) - phi krRef knrRef := rfl
  rw [hΔ]
  linarith

/-- Parametric form of the two one-channel sign switches from a reference
state whose radiative and nonradiative rates are both positive. -/
theorem channel_sign_switch_of_positive_reference {krRef knrRef : ℝ}
    (hkr : 0 < krRef) (hknr : 0 < knrRef) :
    (∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef) ∧
    (∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0) :=
  ⟨sign_switch_radiative hkr hknr,
    sign_switch_nonradiative hkr (le_of_lt hknr)⟩

/-- The card's qualitative corollary that a morphology can switch the sign of
the aggregation response by changing either the radiative or the nonradiative
channel, formalized as a closed existential statement over admissible rates.
One reference state is exhibited such that changing only the aggregation
radiative rate gives a positive response, while changing only the aggregation
nonradiative rate gives a negative response from that same reference state. -/
theorem channel_sign_switch :
    ∃ krRef knrRef : ℝ, 0 < krRef ∧ 0 < knrRef ∧
      (∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef) ∧
      (∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  exact channel_sign_switch_of_positive_reference (krRef := 1) (knrRef := 1)
    (by norm_num) (by norm_num)

/-- Boundary observation: if the reference nonradiative rate is zero then the
reference yield is one, so no aggregation response can be positive.  This is
why the general one-channel sign-switch results assume a positive reference
nonradiative rate. -/
theorem response_nonpos_of_zero_reference_nonradiative (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    delta a b c 0 ≤ 0 := by
  have hden : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have hle : phi a b ≤ 1 := (div_le_one hden).mpr (by linarith)
  have href : phi c 0 = 1 := by
    unfold phi
    rw [add_zero]
    exact div_self (ne_of_gt hc)
  rw [delta, href]
  linarith

end

end AIEMORPH
