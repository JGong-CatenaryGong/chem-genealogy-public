/-
  Proofs for the relation between TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State) and TH-000232 (Photon-Counting Quantum
  Yield of a Single Prompt Emitting State).

  [English] The left Condon-dark ensemble formula
  `⟨kᵣ⟩ = C ‖b‖² σ²` is evaluated for a zero-mean environment.  Under the
  explicit effective-homogeneous-rate bridge `k_r = ⟨kᵣ⟩`, the right
  single-state quantum yield `Φ = k_r / (k_r + k_{nr})` composes to
  `Φ = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`, and the right rate reconstructions
  hold at the bridged rate.  Distinct positive variances produce distinct
  bridged rates and, when `k_{nr} > 0`, distinct yields.

  [中文] 左工件 Condon 暗态系综公式 `⟨kᵣ⟩ = C ‖b‖² σ²` 在零均值环境下求值。
  在显式有效齐次速率桥 `k_r = ⟨kᵣ⟩` 下，右工件单态量子产率
  `Φ = k_r / (k_r + k_{nr})` 复合为
  `Φ = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`，右工件的速率反演恒等式在桥接速率上
  成立。不同的正方差给出不同的桥接速率，并且在 `k_{nr} > 0` 时给出不同的产率。
-/
import Definitions

namespace ChemRelation

open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The environment-mean radiative rate equals the left-hand variance formula
`C ‖b‖² σ²` in the Condon-dark, zero-mean case.

  零均值的 Condon 暗态情形下，环境平均辐射速率等于左工件方差公式
  `C ‖b‖² σ²`。 -/
theorem ensembleRate_eq_variance
    {M : HTVIB.Model E} {Γ : HTVIB.Environment}
    (hCondon : M.mu0 = 0) (hmean : Γ.mean = 0) :
    ensembleRadiativeRate M Γ = M.C * ‖M.b‖ ^ 2 * Γ.variance := by
  unfold ensembleRadiativeRate
  exact HTVIB.meanRate_eq_variance M hCondon Γ hmean

/-- The environment-mean rate equals the variance-form symbol mapping. -/
theorem ensembleRate_eq_varianceRate
    {M : HTVIB.Model E} {Γ : HTVIB.Environment}
    (hCondon : M.mu0 = 0) (hmean : Γ.mean = 0) :
    ensembleRadiativeRate M Γ = varianceRate M Γ := by
  unfold varianceRate
  exact ensembleRate_eq_variance hCondon hmean

/-- Under the left-hand hypotheses, the mean radiative rate is positive when
`b ≠ 0` and the environment variance is positive. -/
theorem ensembleRate_pos
    {M : HTVIB.Model E} {Γ : HTVIB.Environment}
    (hCondon : M.mu0 = 0) (hb : M.b ≠ 0) (hmean : Γ.mean = 0)
    (hvar : 0 < Γ.variance) :
    0 < ensembleRadiativeRate M Γ := by
  rw [ensembleRate_eq_variance hCondon hmean]
  exact mul_pos (mul_pos M.C_pos (sq_pos_of_pos (norm_pos_iff.mpr hb))) hvar

/-- Under the left-hand hypotheses, the two forms of the bridge are
equivalent: `k_r = ⟨kᵣ⟩` iff `k_r = C ‖b‖² σ²`.

  在左工件假设下，桥的两种形式等价：`k_r = ⟨kᵣ⟩` 当且仅当
  `k_r = C ‖b‖² σ²`。 -/
theorem bridge_iff_formula
    {M : HTVIB.Model E} {Γ : HTVIB.Environment} {kr : ℝ}
    (hCondon : M.mu0 = 0) (hmean : Γ.mean = 0) :
    EffectiveRateBridge M Γ kr ↔ EffectiveRateFormula M Γ kr := by
  unfold EffectiveRateBridge EffectiveRateFormula varianceRate
  rw [ensembleRate_eq_variance hCondon hmean]

/-- A bridged rate is positive under the left-hand positivity hypotheses. -/
theorem bridge_rate_pos
    {M : HTVIB.Model E} {Γ : HTVIB.Environment} {kr : ℝ}
    (hCondon : M.mu0 = 0) (hb : M.b ≠ 0) (hmean : Γ.mean = 0)
    (hvar : 0 < Γ.variance) (hbridge : EffectiveRateBridge M Γ kr) :
    0 < kr := by
  rw [hbridge]
  exact ensembleRate_pos hCondon hb hmean hvar

/-- **Core conditional composition.**  Under the left-hand Condon-dark
zero-mean positive-variance hypotheses, the right-hand single-state hypotheses,
and the explicit effective-homogeneous-rate bridge, the right-hand quantum yield
is the variance-dependent fraction `C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`, and all
right-hand photon-count, lifetime and rate-reconstruction identities hold at
the bridged rate.

  **核心条件组合。** 在左工件 Condon 暗态、零均值、正方差假设，右工件单态
  假设，以及显式有效齐次速率桥下，右工件的量子产率为依赖方差的分数
  `C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`，并且右工件的光子计数、寿命与速率
  反演恒等式在桥接速率上全部成立。 -/
theorem resultCore
    {M : HTVIB.Model E} {Γ : HTVIB.Environment}
    {N0 kr knr : ℝ}
    (hCondon : M.mu0 = 0) (hb : M.b ≠ 0)
    (hmean : Γ.mean = 0) (hvar : 0 < Γ.variance)
    (hN0 : 0 < N0) (hknr : 0 ≤ knr)
    (hbridge : EffectiveRateBridge M Γ kr) :
    kr = M.C * ‖M.b‖ ^ 2 * Γ.variance ∧
    0 < kr ∧
    PHOTONQY.quantumYield N0 kr knr = kr / (kr + knr) ∧
    PHOTONQY.quantumYield N0 kr knr = composedYield M Γ knr ∧
    PHOTONQY.lifetime kr knr = (kr + knr)⁻¹ ∧
    PHOTONQY.photonCount N0 kr knr = N0 * kr / (kr + knr) ∧
    kr = PHOTONQY.quantumYield N0 kr knr / PHOTONQY.lifetime kr knr ∧
    knr = (1 - PHOTONQY.quantumYield N0 kr knr) / PHOTONQY.lifetime kr knr := by
  have hrate : kr = M.C * ‖M.b‖ ^ 2 * Γ.variance := by
    rw [hbridge, ensembleRate_eq_variance hCondon hmean]
  have hkr : 0 < kr := by
    rw [hrate]
    exact mul_pos (mul_pos M.C_pos (sq_pos_of_pos (norm_pos_iff.mpr hb))) hvar
  have hratio := PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr
  have hlife : PHOTONQY.lifetime kr knr = (kr + knr)⁻¹ := rfl
  have hcount :=
    PHOTONQY.photonCount_eq (N0 := N0) (kr := kr) (knr := knr) hkr hknr
  have hkrrec := PHOTONQY.radiativeRate_from_yield hN0 hkr hknr
  have hknrrec := PHOTONQY.nonradiativeRate_from_yield hN0 hkr hknr
  have hyieldComposed : PHOTONQY.quantumYield N0 kr knr = composedYield M Γ knr := by
    rw [hratio]
    unfold composedYield varianceRate
    rw [hrate]
  refine ⟨hrate, hkr, hratio, hyieldComposed, hlife, hcount, ?_, ?_⟩
  · simpa [PHOTONQY.radiativeRateFromYield] using hkrrec
  · simpa [PHOTONQY.nonradiativeRateFromYield] using hknrrec

/-- **Yield distinction under fixed positive nonradiative rate.**  Two
environments sharing the same Condon-dark model and having zero mean and
different positive variances produce different bridged quantum yields when
`k_{nr} > 0`.  This composes the left variance-distinction theorem with the
right rate-ratio formula.

  **固定正非辐射速率下的产率区分。** 共用同一 Condon 暗态模型、均值为零但
  方差不同且为正的两个环境，在 `k_{nr} > 0` 时给出不同的桥接量子产率。这把
  左工件方差区分定理与右工件速率比公式复合起来。 -/
theorem yield_distinction
    {M : HTVIB.Model E} {Γ₁ Γ₂ : HTVIB.Environment} {N0 knr : ℝ}
    (hCondon : M.mu0 = 0) (hb : M.b ≠ 0)
    (hmean₁ : Γ₁.mean = 0) (hmean₂ : Γ₂.mean = 0)
    (hvar₁ : 0 < Γ₁.variance) (hvar₂ : 0 < Γ₂.variance)
    (hvarne : Γ₁.variance ≠ Γ₂.variance)
    (hN0 : 0 < N0) (hknr : 0 < knr) :
    PHOTONQY.quantumYield N0 (ensembleRadiativeRate M Γ₁) knr ≠
      PHOTONQY.quantumYield N0 (ensembleRadiativeRate M Γ₂) knr := by
  have hR₁ : 0 < ensembleRadiativeRate M Γ₁ :=
    ensembleRate_pos hCondon hb hmean₁ hvar₁
  have hR₂ : 0 < ensembleRadiativeRate M Γ₂ :=
    ensembleRate_pos hCondon hb hmean₂ hvar₂
  have hratio₁ :=
    PHOTONQY.quantumYield_eq_rateRatio (N0 := N0)
      (kr := ensembleRadiativeRate M Γ₁) (knr := knr) hN0 hR₁ (le_of_lt hknr)
  have hratio₂ :=
    PHOTONQY.quantumYield_eq_rateRatio (N0 := N0)
      (kr := ensembleRadiativeRate M Γ₂) (knr := knr) hN0 hR₂ (le_of_lt hknr)
  rw [hratio₁, hratio₂]
  intro heq
  have hden₁ : ensembleRadiativeRate M Γ₁ + knr ≠ 0 := ne_of_gt (add_pos hR₁ hknr)
  have hden₂ : ensembleRadiativeRate M Γ₂ + knr ≠ 0 := ne_of_gt (add_pos hR₂ hknr)
  have hcross :
      ensembleRadiativeRate M Γ₁ * (ensembleRadiativeRate M Γ₂ + knr) =
        ensembleRadiativeRate M Γ₂ * (ensembleRadiativeRate M Γ₁ + knr) :=
    (div_eq_div_iff hden₁ hden₂).mp heq
  have hprod :
      ensembleRadiativeRate M Γ₁ * knr = ensembleRadiativeRate M Γ₂ * knr := by
    have h := hcross
    ring_nf at h
    linarith
  have hReq : ensembleRadiativeRate M Γ₁ = ensembleRadiativeRate M Γ₂ :=
    mul_right_cancel₀ (ne_of_gt hknr) hprod
  have hRne : ensembleRadiativeRate M Γ₁ ≠ ensembleRadiativeRate M Γ₂ :=
    HTVIB.meanRate_ne_of_variance_ne M hCondon hb Γ₁ Γ₂ hmean₁ hmean₂ hvarne
  exact hRne hReq

end

end ChemRelation
