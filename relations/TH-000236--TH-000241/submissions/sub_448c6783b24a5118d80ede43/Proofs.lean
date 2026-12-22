/-
  Relation TH-000236 (NCVR) <-> TH-000241 (HTVIB)

  Proofs module: template reading of the Condon-dark HT radiative rate,
  positivity and variance monotonicity of the ensemble-mean radiative rate,
  the two-channel yield monotonicity lemma, the concrete variance-4
  environment, and the concrete numerical values used by the witnesses.
-/
import Definitions
import Mathlib.Algebra.Order.GroupWithZero.Basic

namespace ChemRelation

open NCVR HTVIB MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The variance as a nonnegative weight of the left rate template -/

/-- The nuclear-coordinate variance `σ² = ∫ (q - ⟨Q⟩)² dμ` is nonnegative. -/
theorem variance_nonneg (Γ : HTVIB.Environment) : 0 ≤ Γ.variance := by
  unfold HTVIB.Environment.variance
  apply integral_nonneg
  intro q
  exact sq_nonneg (q - Γ.mean)

/-! ## Template reading of the right-side rate and its ensemble mean -/

/-- The right ensemble-mean radiative rate, read through the left rate
template `γ |V|² W` with `γ := C`, `V := ‖b‖`, `W := Γ.variance`. -/
theorem meanRadiativeRate_eq_template (M : HTVIB.Model E) (h : M.mu0 = 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    meanRadiativeRate M Γ = NCVR.nonradiativeRate M.C ‖M.b‖ Γ.variance := by
  unfold meanRadiativeRate
  rw [HTVIB.meanRate_eq_variance M h Γ hmean]
  unfold NCVR.nonradiativeRate NCVR.absSq
  ring

/-- Pointwise positivity of the Condon-dark HT rate obtained by instantiating
the left positivity theorem `NCVR.nonradiativeRate_positive` at
`γ := C`, `V := ‖b‖`, `W := Q²`. -/
theorem radiativeRate_pos_via_template (M : HTVIB.Model E) (h : M.mu0 = 0)
    (hb : M.b ≠ 0) {Q : ℝ} (hQ : Q ≠ 0) : 0 < M.radiativeRate Q := by
  rw [radiativeRate_eq_template M h Q]
  exact NCVR.nonradiativeRate_positive M.C_pos (norm_ne_zero_iff.mpr hb)
    (sq_pos_of_ne_zero hQ)

/-- Ensemble-mean positivity obtained by instantiating
`NCVR.nonradiativeRate_positive` at `W := Γ.variance`. -/
theorem meanRadiativeRate_pos_via_template (M : HTVIB.Model E) (h : M.mu0 = 0)
    (hb : M.b ≠ 0) (Γ : HTVIB.Environment) (hmean : Γ.mean = 0)
    (hvar : 0 < Γ.variance) : 0 < meanRadiativeRate M Γ := by
  rw [meanRadiativeRate_eq_template M h Γ hmean]
  exact NCVR.nonradiativeRate_positive M.C_pos (norm_ne_zero_iff.mpr hb) hvar

/-- Strict monotonicity of the ensemble-mean radiative rate in the variance,
obtained by instantiating `NCVR.nonradiativeRate_aggregation_lt` at
`W := Γ.variance`. -/
theorem meanRadiativeRate_lt_of_variance_lt (M : HTVIB.Model E) (h : M.mu0 = 0)
    (hb : M.b ≠ 0) (Γ₁ Γ₂ : HTVIB.Environment)
    (hmean₁ : Γ₁.mean = 0) (hmean₂ : Γ₂.mean = 0)
    (hvar : Γ₁.variance < Γ₂.variance) :
    meanRadiativeRate M Γ₁ < meanRadiativeRate M Γ₂ := by
  rw [meanRadiativeRate_eq_template M h Γ₁ hmean₁,
    meanRadiativeRate_eq_template M h Γ₂ hmean₂]
  unfold NCVR.nonradiativeRate NCVR.absSq
  exact mul_lt_mul_of_pos_left hvar
    (mul_pos M.C_pos (sq_pos_of_pos (norm_pos_iff.mpr hb)))

/-! ## Two-channel yield monotonicity -/

/-- Pure algebraic comparison of the composed quantum yield
`Φ(k_r, k_nr) = k_r / (k_r + k_nr)`: if the radiative input strictly
increases (`0 ≤ k_r₁ < k_r₂`) and the nonradiative rate strictly decreases
while staying nonnegative (`0 ≤ k_nr₂ < k_nr₁`), then the composed yield
strictly increases. -/
theorem quantumYield_lt_of_both {kr₁ kr₂ knr₁ knr₂ : ℝ}
    (hkr₁ : 0 ≤ kr₁) (hkr : kr₁ < kr₂)
    (hknr₂ : 0 ≤ knr₂) (hknr : knr₂ < knr₁) :
    NCVR.quantumYield kr₁ knr₁ < NCVR.quantumYield kr₂ knr₂ := by
  have hkr₂ : 0 < kr₂ := lt_of_le_of_lt hkr₁ hkr
  have hknr₁ : 0 < knr₁ := lt_of_le_of_lt hknr₂ hknr
  have hd₁ : 0 < kr₁ + knr₁ := by linarith
  have hd₂ : 0 < kr₂ + knr₂ := by linarith
  have hcross : kr₁ * knr₂ < kr₂ * knr₁ := by
    rcases eq_or_lt_of_le hkr₁ with h0 | hpos
    · rw [← h0]
      simpa using mul_pos hkr₂ hknr₁
    · have h1 : kr₁ * knr₂ ≤ kr₁ * knr₁ :=
        mul_le_mul_of_nonneg_left (le_of_lt hknr) (le_of_lt hpos)
      have h2 : kr₁ * knr₁ < kr₂ * knr₁ := mul_lt_mul_of_pos_right hkr hknr₁
      linarith
  unfold NCVR.quantumYield
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith [hcross]

/-- One-sided version: at fixed nonnegative nonradiative rate, the composed
yield strictly increases with the radiative input
(`0 ≤ k_r₁ < k_r₂`). -/
theorem quantumYield_lt_of_radiative_lt {kr₁ kr₂ knr : ℝ}
    (hkr₁ : 0 ≤ kr₁) (hkr : kr₁ < kr₂) (hknr : 0 < knr) :
    NCVR.quantumYield kr₁ knr < NCVR.quantumYield kr₂ knr := by
  have hkr₂ : 0 < kr₂ := lt_of_le_of_lt hkr₁ hkr
  have hd₁ : 0 < kr₁ + knr := by linarith
  have hd₂ : 0 < kr₂ + knr := by linarith
  unfold NCVR.quantumYield
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hkr) (le_of_lt hknr)]

/-! ## Concrete variance-4 zero-mean environment

The right interface supplies two concrete environments: `HTVIB.diracEnv 0`
(variance `0`) and `HTVIB.twoPointEnv` (variance `1`).  For the two-channel
comparison we also use the scaled symmetric two-point law on `{-2, 2}`, which
has mean `0` and variance `4`. -/

/-- Symmetric two-point probability measure on `{-2, 2}` with weight `1/2`
at each point. -/
def fourPointMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-2) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

instance fourPointMeasure_isProbability : IsProbabilityMeasure fourPointMeasure where
  measure_univ := by
    simp only [fourPointMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    have h : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.coe_div (p := 1) (r := 2) (by norm_num : (2 : ℝ≥0) ≠ 0)).symm
    rw [h, ← ENNReal.coe_add, ← ENNReal.coe_one]
    norm_num

lemma integrable_fourPoint (f : ℝ → ℝ) : Integrable f fourPointMeasure := by
  unfold fourPointMeasure
  apply Integrable.add_measure
  · exact (integrable_dirac (a := (-2 : ℝ)) (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (a := (2 : ℝ)) (by simp)).smul_measure (by norm_num)

lemma integral_fourPoint (f : ℝ → ℝ) :
    ∫ q, f q ∂fourPointMeasure = (1 / 2) * f (-2) + (1 / 2) * f 2 := by
  unfold fourPointMeasure
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-2)) :=
    (integrable_dirac (a := (-2 : ℝ)) (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    (integrable_dirac (a := (2 : ℝ)) (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
  norm_num [integral_dirac]

/-- The symmetric two-point environment on `{-2, 2}`. -/
def fourPointEnv : HTVIB.Environment where
  μ := fourPointMeasure
  isProbability := fourPointMeasure_isProbability
  mean_integrable := integrable_fourPoint (fun q : ℝ => q)
  sq_integrable := integrable_fourPoint (fun q : ℝ => q ^ 2)

theorem fourPointEnv_mean : fourPointEnv.mean = 0 := by
  unfold HTVIB.Environment.mean
  change ∫ q, q ∂fourPointMeasure = 0
  rw [integral_fourPoint (fun q : ℝ => q)]
  norm_num

theorem fourPointEnv_variance : fourPointEnv.variance = 4 := by
  unfold HTVIB.Environment.variance
  rw [fourPointEnv_mean]
  have hfun : (fun q : ℝ => (q - 0) ^ 2) = (fun q : ℝ => q ^ 2) := by
    funext q
    simp
  change ∫ q, (q - 0) ^ 2 ∂fourPointMeasure = 4
  rw [hfun, integral_fourPoint (fun q : ℝ => q ^ 2)]
  norm_num

/-! ## Concrete numerical values at `HTVIB.witnessModel` (`C = 1`, `μ₀ = 0`, `b = 1`) -/

theorem witness_meanRadiativeRate_twoPoint :
    meanRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv = 1 := by
  unfold meanRadiativeRate
  rw [HTVIB.meanRate_eq_variance HTVIB.witnessModel HTVIB.witnessModel_condonDark
    HTVIB.twoPointEnv HTVIB.twoPointEnv_mean, HTVIB.twoPointEnv_variance]
  norm_num [HTVIB.witnessModel]

theorem witness_meanRadiativeRate_fourPoint :
    meanRadiativeRate HTVIB.witnessModel fourPointEnv = 4 := by
  unfold meanRadiativeRate
  rw [HTVIB.meanRate_eq_variance HTVIB.witnessModel HTVIB.witnessModel_condonDark
    fourPointEnv fourPointEnv_mean, fourPointEnv_variance]
  norm_num [HTVIB.witnessModel]

end

end ChemRelation