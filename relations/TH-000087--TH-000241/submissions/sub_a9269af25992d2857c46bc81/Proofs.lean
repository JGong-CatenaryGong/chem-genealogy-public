/-
  Proofs for the relation between TH-000087 (Franck–Condon / Huang–Rhys
  Poisson distribution) and TH-000241 (first-order Herzberg–Teller dark-state
  activation).

  The construction pushes the Poisson Franck–Condon weights onto the centered
  coordinate `q_v = L (v - S)`, proves probability/integrability, and computes
  the mean and variance using the left-hand normalization, mean and variance
  identities.  The right-hand ensemble theorem `HTVIB.meanRate_eq_variance`
  then evaluates the mean radiative rate at the constructed environment.

  证明：把 Poission Franck–Condon 权重推到中心化坐标 `q_v = L(v-S)`，验证概率与
  可积性，用左侧归一化、均值与方差恒等式计算矩，再用右侧 `HTVIB.meanRate_eq_variance`
  得到平均辐射速率。
-/

import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemRelation

open MeasureTheory
open scoped BigOperators

noncomputable section

theorem centeredPoissonMeasure_isProbability (S L : ℝ) (hS : 0 ≤ S) :
    IsProbabilityMeasure (centeredPoissonMeasure S L) := by
  constructor
  rw [centeredPoissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hnonneg : ∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v := fun v =>
    FCPOIS.fcIntensity_nonneg S hS v
  have hsum : Summable (FCPOIS.fcIntensity S) := (FCPOIS.hasSum_fcIntensity S).summable
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, FCPOIS.fcIntensity_tsum_sum S,
    ENNReal.ofReal_one]

theorem summable_weight_mul_abs_centered (S L : ℝ) (hS : 0 ≤ S) :
    Summable (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal *
        ‖L * ((v : ℝ) - S)‖) := by
  have hnonneg : ∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v := fun v =>
    FCPOIS.fcIntensity_nonneg S hS v
  have hP : Summable (FCPOIS.fcIntensity S) := (FCPOIS.hasSum_fcIntensity S).summable
  have hvar : Summable (fun v : ℕ =>
      ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v) :=
    (FCPOIS.hasSum_fcIntensity_variance S).summable
  have hfun : (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal *
        ‖L * ((v : ℝ) - S)‖) =
      (fun v : ℕ => FCPOIS.fcIntensity S v * (|L| * |(v : ℝ) - S|)) := by
    funext v
    rw [ENNReal.toReal_ofReal (hnonneg v)]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hfun]
  -- bound by |L| * (|v-S| * P_v) ≤ |L| * ((v-S)^2 + 1) * P_v
  apply Summable.of_nonneg_of_le
  · intro v
    exact mul_nonneg (hnonneg v) (mul_nonneg (abs_nonneg L) (abs_nonneg _))
  · intro v
    have hbound : |(v : ℝ) - S| ≤ ((v : ℝ) - S) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|(v : ℝ) - S| - 1 / 2), abs_nonneg ((v : ℝ) - S),
        sq_abs ((v : ℝ) - S)]
    have hPv : 0 ≤ FCPOIS.fcIntensity S v := hnonneg v
    have hL : 0 ≤ |L| := abs_nonneg L
    calc
      FCPOIS.fcIntensity S v * (|L| * |(v : ℝ) - S|)
          = |L| * (FCPOIS.fcIntensity S v * |(v : ℝ) - S|) := by ring
      _ ≤ |L| * (FCPOIS.fcIntensity S v * (((v : ℝ) - S) ^ 2 + 1)) := by
        gcongr
      _ = FCPOIS.fcIntensity S v * (|L| * (((v : ℝ) - S) ^ 2 + 1)) := by ring
  · -- majorant summable
    have hsumMajor : Summable (fun v : ℕ =>
        |L| * (((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v) +
          |L| * FCPOIS.fcIntensity S v) :=
      (hvar.mul_left |L|).add (hP.mul_left |L|)
    convert hsumMajor using 1
    funext v
    ring

theorem centeredPoissonMeasure_integrable_id (S L : ℝ) (hS : 0 ≤ S) :
    Integrable (fun q : ℝ => q) (centeredPoissonMeasure S L) := by
  apply integrable_sum_dirac
  · intro v
    exact ENNReal.ofReal_ne_top
  · exact summable_weight_mul_abs_centered S L hS

theorem summable_weight_mul_sq (S L : ℝ) (hS : 0 ≤ S) :
    Summable (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal *
        ‖(L * ((v : ℝ) - S)) ^ 2‖) := by
  have hnonneg : ∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v := fun v =>
    FCPOIS.fcIntensity_nonneg S hS v
  have hvar : Summable (fun v : ℕ =>
      ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v) :=
    (FCPOIS.hasSum_fcIntensity_variance S).summable
  have hfun : (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal *
        ‖(L * ((v : ℝ) - S)) ^ 2‖) =
      (fun v : ℕ => L ^ 2 * (((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v)) := by
    funext v
    rw [ENNReal.toReal_ofReal (hnonneg v)]
    have hsq : ‖(L * ((v : ℝ) - S)) ^ 2‖ = L ^ 2 * ((v : ℝ) - S) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      ring
    rw [hsq]
    ring
  rw [hfun]
  exact hvar.mul_left (L ^ 2)

theorem centeredPoissonMeasure_integrable_sq (S L : ℝ) (hS : 0 ≤ S) :
    Integrable (fun q : ℝ => q ^ 2) (centeredPoissonMeasure S L) := by
  apply integrable_sum_dirac
  · intro v
    exact ENNReal.ofReal_ne_top
  · exact summable_weight_mul_sq S L hS


def poissonEnv (S L : ℝ) (hS : 0 ≤ S) : HTVIB.Environment where
  μ := centeredPoissonMeasure S L
  isProbability := centeredPoissonMeasure_isProbability S L hS
  mean_integrable := centeredPoissonMeasure_integrable_id S L hS
  sq_integrable := centeredPoissonMeasure_integrable_sq S L hS

theorem poissonEnv_bridge (S L : ℝ) (hS : 0 ≤ S) :
    PoissonEnvironmentBridge S L (poissonEnv S L hS) := rfl

theorem poissonEnv_mean (S L : ℝ) (hS : 0 ≤ S) :
    (poissonEnv S L hS).mean = 0 := by
  change ∫ q : ℝ, q ∂centeredPoissonMeasure S L = 0
  unfold centeredPoissonMeasure
  rw [integral_sum_dirac_eq_tsum (f := fun q : ℝ => q)
    (c := fun v : ℕ => ENNReal.ofReal (FCPOIS.fcIntensity S v))
    (x := fun v : ℕ => L * ((v : ℝ) - S))
    (fun v => ENNReal.ofReal_ne_top) (summable_weight_mul_abs_centered S L hS)]
  have hnonneg : ∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v := fun v =>
    FCPOIS.fcIntensity_nonneg S hS v
  have h1 : HasSum (fun v : ℕ => (v : ℝ) * FCPOIS.fcIntensity S v) S :=
    FCPOIS.hasSum_fcIntensity_mean S
  have h2 : HasSum (fun v : ℕ => S * FCPOIS.fcIntensity S v) S := by
    simpa using (FCPOIS.hasSum_fcIntensity S).mul_left S
  have hsub : HasSum (fun v : ℕ =>
      ((v : ℝ) - S) * FCPOIS.fcIntensity S v) 0 := by
    have h3 := h1.sub h2
    rw [sub_self] at h3
    convert h3 using 1
    funext v
    ring
  have htarget := hsub.mul_left L
  have hfin : HasSum (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal * (L * ((v : ℝ) - S))) 0 := by
    convert htarget using 1
    · funext v
      rw [ENNReal.toReal_ofReal (hnonneg v)]
      ring
    · ring
  simpa [smul_eq_mul] using hfin.tsum_eq

theorem poissonEnv_variance (S L : ℝ) (hS : 0 ≤ S) :
    (poissonEnv S L hS).variance = L ^ 2 * S := by
  rw [HTVIB.variance_eq_secondMoment _ (poissonEnv_mean S L hS)]
  change ∫ q : ℝ, q ^ 2 ∂centeredPoissonMeasure S L = L ^ 2 * S
  unfold centeredPoissonMeasure
  rw [integral_sum_dirac_eq_tsum (f := fun q : ℝ => q ^ 2)
    (c := fun v : ℕ => ENNReal.ofReal (FCPOIS.fcIntensity S v))
    (x := fun v : ℕ => L * ((v : ℝ) - S))
    (fun v => ENNReal.ofReal_ne_top) (summable_weight_mul_sq S L hS)]
  have hnonneg : ∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v := fun v =>
    FCPOIS.fcIntensity_nonneg S hS v
  have hvar : HasSum (fun v : ℕ =>
      ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v) S :=
    FCPOIS.hasSum_fcIntensity_variance S
  have htarget := hvar.mul_left (L ^ 2)
  have hfin : HasSum (fun v : ℕ =>
      (ENNReal.ofReal (FCPOIS.fcIntensity S v)).toReal *
        (L * ((v : ℝ) - S)) ^ 2) (L ^ 2 * S) := by
    convert htarget using 1
    · funext v
      rw [ENNReal.toReal_ofReal (hnonneg v)]
      ring
  simpa [smul_eq_mul] using hfin.tsum_eq

theorem poissonEnv_variance_eq_mappedVariance (S L : ℝ) (hS : 0 ≤ S) :
    (poissonEnv S L hS).variance = mappedVariance S L := by
  rw [poissonEnv_variance]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem poissonEnv_meanRate (S L : ℝ) (hS : 0 ≤ S) (N : HTVIB.Model E)
    (hμ0 : N.mu0 = 0) :
    ∫ q, N.radiativeRate q ∂(poissonEnv S L hS).μ =
      N.C * ‖N.b‖ ^ 2 * (L ^ 2 * S) := by
  rw [HTVIB.meanRate_eq_variance N hμ0 (poissonEnv S L hS) (poissonEnv_mean S L hS),
    poissonEnv_variance S L hS]

theorem poissonEnv_meanRate_eq_leftMean (S L : ℝ) (hS : 0 ≤ S)
    (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) :
    ∫ q, N.radiativeRate q ∂(poissonEnv S L hS).μ =
      N.C * ‖N.b‖ ^ 2 * L ^ 2 *
        ∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity S v := by
  rw [poissonEnv_meanRate S L hS N hμ0, FCPOIS.fcIntensity_tsum_mean]
  ring

theorem poissonEnv_meanRate_eq_leftVariance (S L : ℝ) (hS : 0 ≤ S)
    (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) :
    ∫ q, N.radiativeRate q ∂(poissonEnv S L hS).μ =
      N.C * ‖N.b‖ ^ 2 * L ^ 2 *
        ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v := by
  rw [poissonEnv_meanRate S L hS N hμ0, FCPOIS.fcIntensity_tsum_variance]
  ring

theorem model_S_pos (M : FCPOIS.DisplacedEqualFrequencyModel) (hΔq : M.Δq ≠ 0) :
    0 < M.S := by
  refine lt_of_le_of_ne M.S_nonneg ?_
  intro h0
  exact hΔq ((FCPOIS.DisplacedEqualFrequencyModel.S_eq_zero_iff M).mp h0.symm)

def modelEnv (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ)
    (hΔq : M.Δq ≠ 0) : HTVIB.Environment :=
  poissonEnv M.S L (le_of_lt (model_S_pos M hΔq))

theorem modelEnv_bridge (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ)
    (hΔq : M.Δq ≠ 0) :
    PoissonEnvironmentBridge M.S L (modelEnv M L hΔq) := rfl

theorem modelEnv_mean (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ)
    (hΔq : M.Δq ≠ 0) : (modelEnv M L hΔq).mean = 0 :=
  poissonEnv_mean M.S L (le_of_lt (model_S_pos M hΔq))

theorem modelEnv_variance (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ)
    (hΔq : M.Δq ≠ 0) : (modelEnv M L hΔq).variance = L ^ 2 * M.S :=
  poissonEnv_variance M.S L (le_of_lt (model_S_pos M hΔq))

theorem modelEnv_variance_eq_mappedVariance (M : FCPOIS.DisplacedEqualFrequencyModel)
    (L : ℝ) (hΔq : M.Δq ≠ 0) :
    (modelEnv M L hΔq).variance = mappedVariance M.S L := by
  rw [modelEnv_variance]
  rfl

theorem modelEnv_meanRate (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ)
    (hΔq : M.Δq ≠ 0) (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) :
    ∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ =
      N.C * ‖N.b‖ ^ 2 * L ^ 2 * (M.reorganizationEnergy / (M.hbar * M.ω)) := by
  rw [modelEnv, poissonEnv_meanRate _ _ _ N hμ0,
    FCPOIS.DisplacedEqualFrequencyModel.S_eq_lambda_div]
  ring



theorem poissonEnv_meanRate_ne (S₁ S₂ L : ℝ) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (hL : L ≠ 0) (hS : S₁ ≠ S₂) (N : HTVIB.Model E) (hμ0 : N.mu0 = 0)
    (hb : N.b ≠ 0) :
    ∫ q, N.radiativeRate q ∂(poissonEnv S₁ L hS₁).μ ≠
      ∫ q, N.radiativeRate q ∂(poissonEnv S₂ L hS₂).μ := by
  have hvar : (poissonEnv S₁ L hS₁).variance ≠ (poissonEnv S₂ L hS₂).variance := by
    rw [poissonEnv_variance, poissonEnv_variance]
    intro h
    exact hS (mul_left_cancel₀ (pow_ne_zero 2 hL) h)
  exact HTVIB.meanRate_ne_of_variance_ne N hμ0 hb
    (poissonEnv S₁ L hS₁) (poissonEnv S₂ L hS₂)
    (poissonEnv_mean S₁ L hS₁) (poissonEnv_mean S₂ L hS₂) hvar

theorem modelEnv_meanRate_ne (M₁ M₂ : FCPOIS.DisplacedEqualFrequencyModel)
    (L : ℝ) (hL : L ≠ 0) (hΔq₁ : M₁.Δq ≠ 0) (hΔq₂ : M₂.Δq ≠ 0)
    (hS : M₁.S ≠ M₂.S) (N : HTVIB.Model E) (hμ0 : N.mu0 = 0)
    (hb : N.b ≠ 0) :
    ∫ q, N.radiativeRate q ∂(modelEnv M₁ L hΔq₁).μ ≠
      ∫ q, N.radiativeRate q ∂(modelEnv M₂ L hΔq₂).μ := by
  have hvar : (modelEnv M₁ L hΔq₁).variance ≠ (modelEnv M₂ L hΔq₂).variance := by
    rw [modelEnv_variance, modelEnv_variance]
    intro h
    exact hS (mul_left_cancel₀ (pow_ne_zero 2 hL) h)
  exact HTVIB.meanRate_ne_of_variance_ne N hμ0 hb
    (modelEnv M₁ L hΔq₁) (modelEnv M₂ L hΔq₂)
    (modelEnv_mean M₁ L hΔq₁) (modelEnv_mean M₂ L hΔq₂) hvar

/-- Concrete kernel physical constants used for the nonempty witness:
    all constants are chosen as `1`, except `h = 2π`, so that `ħ = h/(2π) = 1`. -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 2 * Real.pi
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by positivity
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Concrete left-hand displaced equal-frequency model with `m = ω = 1`,
    `Δq = 2` and `ħ = 1`, hence `S = 2`. -/
def witnessLeftModel : FCPOIS.DisplacedEqualFrequencyModel where
  consts := witnessConstants
  m := 1
  ω := 1
  Δq := 2
  mass_pos := by norm_num
  omega_pos := by norm_num

theorem witnessLeftModel_S : witnessLeftModel.S = 2 := by
  unfold FCPOIS.DisplacedEqualFrequencyModel.S
  unfold witnessLeftModel witnessConstants
  unfold FCPOIS.DisplacedEqualFrequencyModel.hbar FCPOIS.reducedPlanck
  norm_num [Real.pi_ne_zero]

theorem witnessLeftModel_displacement_ne_zero : witnessLeftModel.Δq ≠ 0 := by
  norm_num [witnessLeftModel]

/-- Concrete nonempty witness for the composition: the environment generated
    by the left model with `S = 2` and `L = 1`, paired with the right-hand
    concrete Condon-dark model `HTVIB.witnessModel`.  Its variance is `2` and
    the mean radiative rate is exactly `2`. -/
theorem witness_values :
    (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).mean = 0 ∧
      (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).variance = 2 ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ) = 2 ∧
      (∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity 2 v) = 2 ∧
      (∑' v : ℕ, ((v : ℝ) - 2) ^ 2 * FCPOIS.fcIntensity 2 v) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact modelEnv_mean _ _ _
  · rw [modelEnv_variance, witnessLeftModel_S]
    norm_num
  · rw [modelEnv_meanRate witnessLeftModel 1 witnessLeftModel_displacement_ne_zero
      HTVIB.witnessModel HTVIB.witnessModel_condonDark]
    rw [← FCPOIS.DisplacedEqualFrequencyModel.S_eq_lambda_div, witnessLeftModel_S]
    norm_num [HTVIB.witnessModel]
  · rw [FCPOIS.fcIntensity_tsum_mean]
  · rw [FCPOIS.fcIntensity_tsum_variance]

end

end ChemRelation
