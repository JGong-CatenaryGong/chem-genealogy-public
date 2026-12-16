/-
Concrete non-vacuity witnesses for TH-000241.

The electronic vector space is taken to be `ℝ` with `C = 1`, `μ₀ = 0`, and
`b = 1`.  For the environment we use the Dirac measure at `0` (mean `0`,
variance `0`) and the symmetric two-point probability measure on `{-1, 1}`
(mean `0`, variance `1`).  The witness checks the pointwise activation law,
the ensemble formula `⟨k_r⟩ = C ‖b‖² σ²`, and the variance-distinction theorem
on explicit models.
-/
import Statements
import Mathlib.MeasureTheory.Function.L1Space.Integrable

namespace HTVIB

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The concrete Condon-dark model `C = 1`, `μ₀ = 0`, `b = 1` in `E = ℝ`. -/
def witnessModel : Model ℝ where
  C := 1
  C_pos := by norm_num
  mu0 := 0
  b := 1

theorem witnessModel_condonDark : witnessModel.mu0 = 0 := rfl

theorem witnessModel_b_ne_zero : witnessModel.b ≠ 0 := by
  simp [witnessModel]

theorem witness_rate_values :
    witnessModel.radiativeRate 0 = 0 ∧ witnessModel.radiativeRate 1 = 1 ∧
      0 < witnessModel.radiativeRate 1 := by
  have h0 : witnessModel.radiativeRate 0 = 0 := by
    rw [rate_of_condonDark witnessModel witnessModel_condonDark 0]
    norm_num [witnessModel]
  have h1 : witnessModel.radiativeRate 1 = 1 := by
    rw [rate_of_condonDark witnessModel witnessModel_condonDark 1]
    norm_num [witnessModel]
  have hpos : 0 < witnessModel.radiativeRate 1 :=
    rate_pos_of_condonDark witnessModel witnessModel_condonDark
      witnessModel_b_ne_zero (by norm_num : (1 : ℝ) ≠ 0)
  exact ⟨h0, h1, hpos⟩

theorem witness_pointwise_activation :
    witnessModel.IsCondonDark ∧ witnessModel.b ≠ 0 ∧
      0 < witnessModel.radiativeRate 1 := by
  exact ⟨witnessModel_condonDark, witnessModel_b_ne_zero, witness_rate_values.2.2⟩

/-- The Dirac probability measure at a real point. -/
def diracEnv (x : ℝ) : Environment where
  μ := Measure.dirac x
  isProbability := inferInstance
  mean_integrable := integrable_dirac (a := x) (by simp)
  sq_integrable := integrable_dirac (a := x) (by simp)

theorem diracEnv_mean (x : ℝ) : (diracEnv x).mean = x := by
  unfold Environment.mean
  simp [diracEnv]

theorem diracEnv_variance (x : ℝ) : (diracEnv x).variance = 0 := by
  unfold Environment.variance
  rw [diracEnv_mean x]
  change ∫ q, (q - x) ^ 2 ∂Measure.dirac x = 0
  simp

/-- The symmetric two-point probability measure on `{-1, 1}`. -/
def twoPointMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance twoPointMeasure_isProbability : IsProbabilityMeasure twoPointMeasure where
  measure_univ := by
    simp only [twoPointMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    have h : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.coe_div (p := 1) (r := 2) (by norm_num : (2 : ℝ≥0) ≠ 0)).symm
    rw [h, ← ENNReal.coe_add, ← ENNReal.coe_one]
    norm_num

lemma integrable_twoPoint (f : ℝ → ℝ) : Integrable f twoPointMeasure := by
  unfold twoPointMeasure
  apply Integrable.add_measure
  · exact (integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num)

lemma integral_twoPoint (f : ℝ → ℝ) :
    ∫ q, f q ∂twoPointMeasure = (1 / 2) * f (-1) + (1 / 2) * f 1 := by
  unfold twoPointMeasure
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
    (integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
  norm_num [integral_dirac]

/-- The symmetric two-point environment. -/
def twoPointEnv : Environment where
  μ := twoPointMeasure
  isProbability := twoPointMeasure_isProbability
  mean_integrable := integrable_twoPoint (fun q : ℝ => q)
  sq_integrable := integrable_twoPoint (fun q : ℝ => q ^ 2)

theorem twoPointEnv_mean : twoPointEnv.mean = 0 := by
  unfold Environment.mean
  change ∫ q, q ∂twoPointMeasure = 0
  rw [integral_twoPoint (fun q : ℝ => q)]
  norm_num

theorem twoPointEnv_variance : twoPointEnv.variance = 1 := by
  unfold Environment.variance
  rw [twoPointEnv_mean]
  have hfun : (fun q : ℝ => (q - 0) ^ 2) = (fun q : ℝ => q ^ 2) := by
    funext q
    simp
  change ∫ q, (q - 0) ^ 2 ∂twoPointMeasure = 1
  rw [hfun, integral_twoPoint (fun q : ℝ => q ^ 2)]
  norm_num

theorem witness_meanRate_dirac :
    ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ = 0 := by
  rw [meanRate_eq_variance witnessModel witnessModel_condonDark (diracEnv 0)
    (diracEnv_mean 0), diracEnv_variance 0]
  norm_num [witnessModel]

theorem witness_meanRate_twoPoint :
    ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ = 1 := by
  rw [meanRate_eq_variance witnessModel witnessModel_condonDark twoPointEnv
    twoPointEnv_mean, twoPointEnv_variance]
  norm_num [witnessModel]

theorem witness_variance_distinction :
    (diracEnv 0).variance ≠ twoPointEnv.variance ∧
      ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ ≠
        ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ := by
  constructor
  · rw [diracEnv_variance 0, twoPointEnv_variance]
    norm_num
  · rw [witness_meanRate_dirac, witness_meanRate_twoPoint]
    norm_num

/-- The general variance-distinction theorem applied to the concrete witness. -/
theorem witness_main_theorem_instance :
    ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ ≠
      ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ :=
  meanRate_ne_of_variance_ne witnessModel witnessModel_condonDark
    witnessModel_b_ne_zero (diracEnv 0) twoPointEnv (diracEnv_mean 0)
    twoPointEnv_mean
    (by rw [diracEnv_variance 0, twoPointEnv_variance]; norm_num)

/-- Bundled non-vacuity witness for the pointwise and ensemble conclusions. -/
theorem witness_bundle :
    witnessModel.IsCondonDark ∧ witnessModel.b ≠ 0 ∧
      (diracEnv 0).mean = 0 ∧ twoPointEnv.mean = 0 ∧
      (diracEnv 0).variance = 0 ∧ twoPointEnv.variance = 1 ∧
      witnessModel.radiativeRate 1 = 1 ∧
      ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ = 0 ∧
      ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ = 1 := by
  refine ⟨witnessModel_condonDark, witnessModel_b_ne_zero, diracEnv_mean 0,
    twoPointEnv_mean, diracEnv_variance 0, twoPointEnv_variance,
    witness_rate_values.2.1, witness_meanRate_dirac, witness_meanRate_twoPoint⟩

end

end HTVIB
