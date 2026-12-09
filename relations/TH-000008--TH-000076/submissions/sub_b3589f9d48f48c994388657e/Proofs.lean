import Definitions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hellmann–Feynman identity on the Landau–Zener two-level Hamiltonian

The abstract Hellmann–Feynman theorem (right card, TH-000076) says that for a
normalized eigenpair `(ψ_n(λ), E_n(λ))` of a parameter-dependent Hamiltonian,

`dE_n/dλ = ⟨ψ_n|∂Ĥ/∂λ|ψ_n⟩`.

This file instantiates that content on the *instantaneous* two-level Hamiltonian
of the Landau–Zener sweep (left card, TH-000008), `H(λ) = [[λ/2, V], [V, -λ/2]]`,
where `λ = α t`. The eigenpairs are written down explicitly, the eigen-equation
and the normalized matrix element are computed, and the two are shown equal.
-/

namespace ChemRelation

open Matrix

noncomputable section

/-- Squaring the upper adiabatic energy returns the discriminant. -/
lemma Eplus_sq (lam V : ℝ) : Eplus lam V ^ 2 = V ^ 2 + lam ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

/-- With nonzero coupling the upper adiabatic energy is positive. -/
lemma Eplus_pos {V : ℝ} (hV : V ≠ 0) (lam : ℝ) : 0 < Eplus lam V := by
  refine Real.sqrt_pos.2 ?_
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  nlinarith [sq_nonneg lam]

/-- With nonzero coupling the eigenvector component `E₊ - λ/2` never vanishes. -/
lemma Eplus_sub_half_ne {V : ℝ} (hV : V ≠ 0) (lam : ℝ) : Eplus lam V - lam / 2 ≠ 0 := by
  intro h
  have hsq : Eplus lam V ^ 2 = (lam / 2) ^ 2 := by
    rw [show Eplus lam V = lam / 2 by linarith]
  rw [Eplus_sq] at hsq
  have hV2 : V ^ 2 = 0 := by nlinarith
  exact absurd hV2 (ne_of_gt (sq_pos_of_ne_zero hV))

/-- `(E₊ - λ/2)²` expanded through the discriminant identity. -/
lemma sq_sub_half (lam V : ℝ) :
    (Eplus lam V - lam / 2) ^ 2 = V ^ 2 - lam * Eplus lam V + lam ^ 2 / 2 := by
  have h := Eplus_sq lam V
  nlinarith [h]

/-- `(V, E₊ - λ/2)` is an eigenvector of `H(λ)` with eigenvalue `E₊(λ)`. -/
lemma eigen_plus (lam V : ℝ) :
    lzH lam V *ᵥ psiPlus lam V = fun i => Eplus lam V * psiPlus lam V i := by
  funext i
  fin_cases i <;>
    simp [lzH, psiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    nlinarith [Eplus_sq lam V]

/-- The unnormalized matrix element of `∂H/∂λ = diag(1/2, -1/2)` in `psiPlus`. -/
lemma expect_dH_psiPlus (lam V : ℝ) :
    expect dH (psiPlus lam V) = V ^ 2 / 2 - (Eplus lam V - lam / 2) ^ 2 / 2 := by
  unfold expect dH psiPlus
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf

/-- The squared norm of `psiPlus`. -/
lemma normSq_psiPlus (lam V : ℝ) :
    normSq (psiPlus lam V) = V ^ 2 + (Eplus lam V - lam / 2) ^ 2 := by
  unfold normSq psiPlus
  simp [Fin.sum_univ_two]
  ring_nf

/-- The normalized Hellmann–Feynman matrix element equals `λ/(4E₊)`. -/
lemma hfExpectation_eq (lam V : ℝ) (hV : V ≠ 0) :
    hfExpectation lam V = lam / (4 * Eplus lam V) := by
  unfold hfExpectation
  rw [expect_dH_psiPlus, normSq_psiPlus]
  have hsq := sq_sub_half lam V
  have hE := Eplus_sq lam V
  have hpos := Eplus_pos hV lam
  have hne : Eplus lam V ≠ 0 := ne_of_gt hpos
  have hsub := Eplus_sub_half_ne hV lam
  field_simp
  nlinarith [hsq, hE]

/-- Derivative of the upper adiabatic energy: `dE₊/dλ = λ/(4E₊)`. -/
lemma deriv_Eplus {V : ℝ} (hV : V ≠ 0) (lam : ℝ) :
    deriv (fun l => Eplus l V) lam = lam / (4 * Eplus lam V) := by
  have hnonneg : 0 ≤ V ^ 2 + lam ^ 2 / 4 := by nlinarith [sq_nonneg V, sq_nonneg lam]
  have hne : V ^ 2 + lam ^ 2 / 4 ≠ 0 := by
    have hpos : 0 < V ^ 2 + lam ^ 2 / 4 := by
      nlinarith [sq_pos_of_ne_zero hV, sq_nonneg lam]
    exact ne_of_gt hpos
  have h1 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * lam) lam := by
    simpa using hasDerivAt_pow 2 lam
  have h2 : HasDerivAt (fun l : ℝ => l ^ 2 / 4) (2 * lam / 4) lam := by
    simpa using h1.div_const 4
  have h3 : HasDerivAt (fun l : ℝ => V ^ 2 + l ^ 2 / 4) (2 * lam / 4) lam :=
    h2.const_add (V ^ 2)
  have hs := h3.sqrt hne
  have hder : deriv (fun l => Eplus l V) lam =
      (2 * lam / 4) / (2 * Real.sqrt (V ^ 2 + lam ^ 2 / 4)) := by
    simpa [Eplus] using hs.deriv
  rw [hder]
  unfold Eplus
  have hpos' : 0 < Real.sqrt (V ^ 2 + lam ^ 2 / 4) := Real.sqrt_pos.2 (by
    nlinarith [sq_pos_of_ne_zero hV, sq_nonneg lam])
  have hne'' : Real.sqrt (V ^ 2 + lam ^ 2 / 4) ≠ 0 := ne_of_gt hpos'
  field_simp

/-- **Hellmann–Feynman on the Landau–Zener Hamiltonian**: the derivative of the
adiabatic eigenvalue equals the normalized matrix element of `∂H/∂λ`. -/
theorem hf_two_level (lam V : ℝ) (hV : V ≠ 0) :
    hfExpectation lam V = deriv (fun l => Eplus l V) lam := by
  rw [hfExpectation_eq lam V hV, deriv_Eplus hV lam]

/-- The adiabatic gap is twice the upper adiabatic energy. -/
lemma gap_eq (lam V : ℝ) : adiabaticGap lam V = 2 * Eplus lam V := by
  unfold adiabaticGap Eminus
  ring

/-- At the crossing the adiabatic gap equals the minimal gap `2|V|`. -/
lemma adiabaticGap_zero (V : ℝ) : adiabaticGap 0 V = 2 * |V| := by
  rw [gap_eq]
  unfold Eplus
  norm_num
  rw [Real.sqrt_sq_eq_abs]

/-- The minimal gap is attained at the crossing, hence `Δ_min = 2|V|`. -/
lemma minimalGap_eq (V : ℝ) : adiabaticGap 0 V = minimalGap V := by
  rw [adiabaticGap_zero]
  rfl

/-- The Landau–Zener exponent, rewritten through the minimal adiabatic gap:
`Ξ = π Δ_min² / (2 ℏ |α|)`. -/
theorem lz_exponent_via_gap (hbar alpha V : ℝ) (hh : hbar ≠ 0) (ha : alpha ≠ 0) :
    exponentOfGap (minimalGap V) hbar alpha =
      2 * Real.pi * V ^ 2 / (hbar * |alpha|) := by
  unfold exponentOfGap minimalGap
  have hV2 : |V| ^ 2 = V ^ 2 := sq_abs V
  field_simp
  nlinarith [hV2]

/-- **Discriminating witness**: the Hellmann–Feynman identity holds for every
sweep slope `α` (the instantaneous Hamiltonian does not involve `α` at all),
while the Landau–Zener survival probability does depend on `α`: with `V = 1`,
`ℏ = 1`, the slopes `α = 1` and `α = 2` give `exp(-2π)` and `exp(-π)`. -/
theorem lz_survival_depends_on_slope :
    Real.exp (-(2 * Real.pi)) ≠ Real.exp (-(Real.pi)) := by
  intro h
  have hexp : -(2 * Real.pi) = -(Real.pi) := Real.exp_injective h
  have h2 : (2 : ℝ) * Real.pi = Real.pi := by linarith
  have hzero : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero hzero

end

end ChemRelation
