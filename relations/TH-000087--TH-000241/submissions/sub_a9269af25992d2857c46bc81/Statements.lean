/-
  Public statements for the conditional composition between TH-000087
  (Franck–Condon / Huang–Rhys Poisson distribution) and TH-000241
  (first-order Herzberg–Teller dark-state activation).

  `ChemRelation.Result` composes the left Poisson moments with the right
  ensemble formula at the explicitly constructed centered-Poisson environment,
  and records the concrete witness `S = 2`, `L = 1`, `C = 1`, `b = 1`,
  `μ₀ = 0`.  Boundary lemmas record the `b = 0` and `S = 0` degenerations and
  the fact that the left Poisson data alone do not determine the right-hand
  environment.

  主声明记录在显式构造的中心化 Poisson 环境下左右理论的组合关系；边界引理记录
  `b=0`、`S=0` 退化与左侧数据不能确定右侧环境的事实。
-/

import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemRelation

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem leftData_not_determine_environment (_M : FCPOIS.DisplacedEqualFrequencyModel)
    (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) (hb : N.b ≠ 0) :
    ∃ Γ₁ Γ₂ : HTVIB.Environment,
      Γ₁.mean = 0 ∧ Γ₂.mean = 0 ∧ Γ₁.variance ≠ Γ₂.variance ∧
        (∫ q, N.radiativeRate q ∂Γ₁.μ) ≠ (∫ q, N.radiativeRate q ∂Γ₂.μ) := by
  refine ⟨HTVIB.diracEnv 0, HTVIB.twoPointEnv,
    HTVIB.diracEnv_mean 0, HTVIB.twoPointEnv_mean, ?_, ?_⟩
  · rw [HTVIB.diracEnv_variance 0, HTVIB.twoPointEnv_variance]
    norm_num
  · exact HTVIB.meanRate_ne_of_variance_ne N hμ0 hb
      (HTVIB.diracEnv 0) HTVIB.twoPointEnv
      (HTVIB.diracEnv_mean 0) HTVIB.twoPointEnv_mean
      (by rw [HTVIB.diracEnv_variance 0, HTVIB.twoPointEnv_variance]; norm_num)

theorem boundary_b_zero_meanRate_zero (S L : ℝ) (hS : 0 ≤ S)
    (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) (hb0 : N.b = 0) :
    ∫ q, N.radiativeRate q ∂(poissonEnv S L hS).μ = 0 := by
  rw [poissonEnv_meanRate S L hS N hμ0]
  simp [hb0]

theorem boundary_S_zero_variance_zero (L : ℝ) :
    (poissonEnv 0 L (le_refl 0)).variance = 0 := by
  rw [poissonEnv_variance]
  ring

theorem boundary_S_zero_pointwise_zero (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) :
    N.radiativeRate 0 = 0 := by
  rw [HTVIB.rate_of_condonDark N hμ0 0]
  ring

/-- **Main relation declaration.**  Conditional composition of the left
    TH-000087 Poisson Franck–Condon distribution with the right
    TH-000241 first-order Herzberg–Teller environment formula.

    For a left displaced equal-frequency model `M` with nonzero displacement and
    a positive reference length `L`, the right-hand environment obtained from
    the centered Poisson law `Q = L (v - M.S)` with weights `P_v = M.intensity v`
    has mean `0` and variance `L² M.S`.  For every right-hand Condon-dark model
    `N` with `b ≠ 0`, the right-hand ensemble mean radiative rate is
    `C ‖b‖² L² M.S`; equivalently it is `C ‖b‖² L²` times the left-hand mean
    `∑ v P_v`, the left-hand variance `∑ (v - M.S)² P_v`, and the left-hand
    reorganization-energy display `λ/(ħω)`.  The mean rate is strictly positive.

    This is a conditional composition under the explicit environment/scale
    convention of `Definitions.lean`; it is not a physical identification of the
    vibrational Franck–Condon distribution with a nuclear-coordinate
    distribution, nor a claim that the two electronic transitions are the same. -/
theorem Result (M : FCPOIS.DisplacedEqualFrequencyModel) (L : ℝ) (hL : 0 < L)
    (hΔq : M.Δq ≠ 0) (N : HTVIB.Model E) (hμ0 : N.mu0 = 0) (hb : N.b ≠ 0) :
    PoissonEnvironmentBridge M.S L (modelEnv M L hΔq) ∧
      (modelEnv M L hΔq).mean = 0 ∧
      (modelEnv M L hΔq).variance = mappedVariance M.S L ∧
      (∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ) =
        N.C * ‖N.b‖ ^ 2 * (modelEnv M L hΔq).variance ∧
      0 < ∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ ∧
      (∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ) =
        N.C * ‖N.b‖ ^ 2 * L ^ 2 *
          ∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity M.S v ∧
      (∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ) =
        N.C * ‖N.b‖ ^ 2 * L ^ 2 *
          ∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * FCPOIS.fcIntensity M.S v ∧
      (∫ q, N.radiativeRate q ∂(modelEnv M L hΔq).μ) =
        N.C * ‖N.b‖ ^ 2 * L ^ 2 *
          (M.reorganizationEnergy / (M.hbar * M.ω)) := by
  refine ⟨modelEnv_bridge M L hΔq, modelEnv_mean M L hΔq,
    modelEnv_variance_eq_mappedVariance M L hΔq, ?_, ?_, ?_, ?_, ?_⟩
  · exact HTVIB.meanRate_eq_variance N hμ0 (modelEnv M L hΔq)
      (modelEnv_mean M L hΔq)
  · rw [modelEnv_meanRate M L hΔq N hμ0,
      ← FCPOIS.DisplacedEqualFrequencyModel.S_eq_lambda_div]
    have hS : 0 < M.S := model_S_pos M hΔq
    have hbpos : 0 < ‖N.b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    have hL2 : 0 < L ^ 2 := by positivity
    exact mul_pos (mul_pos (mul_pos N.C_pos hbpos) hL2) hS
  · rw [modelEnv_meanRate M L hΔq N hμ0, FCPOIS.fcIntensity_tsum_mean,
      ← FCPOIS.DisplacedEqualFrequencyModel.S_eq_lambda_div]
  · rw [modelEnv_meanRate M L hΔq N hμ0, FCPOIS.fcIntensity_tsum_variance,
      ← FCPOIS.DisplacedEqualFrequencyModel.S_eq_lambda_div]
  · exact modelEnv_meanRate M L hΔq N hμ0

/-- Nonempty concrete instance of `ChemRelation.Result`: left model with
    `m = ω = 1`, `ħ = 1`, `Δq = 2` (so `S = 2`), reference length `L = 1`, and
    the right-hand concrete Condon-dark witness `HTVIB.witnessModel`. -/
theorem witness_Result :
    PoissonEnvironmentBridge witnessLeftModel.S 1
        (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero) ∧
      (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).mean = 0 ∧
      (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).variance =
        mappedVariance witnessLeftModel.S 1 ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ) =
        HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 *
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).variance ∧
      0 < ∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ) =
        HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 * 1 ^ 2 *
          ∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity witnessLeftModel.S v ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ) =
        HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 * 1 ^ 2 *
          ∑' v : ℕ, ((v : ℝ) - witnessLeftModel.S) ^ 2 *
            FCPOIS.fcIntensity witnessLeftModel.S v ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂
          (modelEnv witnessLeftModel 1 witnessLeftModel_displacement_ne_zero).μ) =
        HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 * 1 ^ 2 *
          (witnessLeftModel.reorganizationEnergy /
            (witnessLeftModel.hbar * witnessLeftModel.ω)) := by
  simpa using Result witnessLeftModel 1 (by norm_num)
    witnessLeftModel_displacement_ne_zero HTVIB.witnessModel
    HTVIB.witnessModel_condonDark HTVIB.witnessModel_b_ne_zero

end

end ChemRelation
