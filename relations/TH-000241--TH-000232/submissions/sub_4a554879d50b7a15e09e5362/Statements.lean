/-
  Main declarations for the relation between TH-000241 (Herzberg–Teller
  Non-Condon Radiative Activation of a Dark State) and TH-000232
  (Photon-Counting Quantum Yield of a Single Prompt Emitting State).

  [English] `ChemRelation.Result` composes the left Condon-dark ensemble-mean
  radiative rate with the right single-state photon-counting quantum yield
  under the explicit effective-homogeneous-rate bridge `k_r = ⟨kᵣ⟩` and the
  added homogeneous nonradiative rate `k_{nr} ≥ 0`.  It proves that the
  ensemble-mean rate is `C ‖b‖² σ²`, that it is positive when `b ≠ 0` and
  `σ² > 0`, that the right yield is
  `C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`, and that the right photon count, lifetime
  and rate reconstructions hold at the bridged rate.  The zero-variance and
  zero-nonradiative boundaries record where the composition's hypotheses become
  critical, and `ChemRelation.Witness.witness_Result` instantiates the relation
  at the concrete left witness model and symmetric two-point environment.

  [中文] `ChemRelation.Result` 在显式有效齐次速率桥 `k_r = ⟨kᵣ⟩` 与新增齐次
  非辐射速率 `k_{nr} ≥ 0` 下，把左工件 Condon 暗态系综平均辐射速率与右工件
  单态计数量子产率复合起来。它证明环境平均速率为 `C ‖b‖² σ²`，在 `b ≠ 0`
  且 `σ² > 0` 时为正，右工件产率为
  `C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`，并且右工件的光子计数、寿命与速率反演
  恒等式在桥接速率上成立。零方差与零非辐射边界记录复合假设的临界情形；
  `ChemRelation.Witness.witness_Result` 在具体左工件见证模型与对称两点环境上
  实例化本关系。
-/
import Proofs

namespace ChemRelation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Main declaration.**  For a left-hand Condon-dark first-order model `M`
with `b ≠ 0`, a zero-mean environment `Γ` with positive variance, a right-hand
initial population `N₀ > 0`, a nonnegative homogeneous nonradiative rate
`k_{nr}`, and an explicit effective-homogeneous-rate bridge
`k_r = ⟨kᵣ⟩`, the composed quantum-yield relation holds: the bridged rate equals
`C ‖b‖² σ²` and is positive; the right photon-counting quantum yield equals
`k_r / (k_r + k_{nr}) = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`; the right lifetime
and photon count take their single-state values; and the right rate
reconstructions `k_r = Φ / τ` and `k_{nr} = (1 - Φ) / τ` hold at the bridged
rate.

  **主声明。** 对左工件 Condon 暗态一阶模型 `M`（`b ≠ 0`）、零均值且方差为正
  的环境 `Γ`、右工件初始布居 `N₀ > 0`、非负齐次非辐射速率 `k_{nr}`，以及
  显式有效齐次速率桥 `k_r = ⟨kᵣ⟩`，复合量子产率关系成立：桥接速率等于
  `C ‖b‖² σ²` 且为正；右工件计数量子产率等于
  `k_r / (k_r + k_{nr}) = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`；右工件寿命与
  光子计数取单态值；右工件速率反演 `k_r = Φ / τ` 与 `k_{nr} = (1 - Φ) / τ`
  在桥接速率上成立。 -/
theorem Result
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
    knr = (1 - PHOTONQY.quantumYield N0 kr knr) / PHOTONQY.lifetime kr knr :=
  resultCore hCondon hb hmean hvar hN0 hknr hbridge

/-- **Zero-variance boundary.**  For a zero-mean Condon-dark environment with
zero variance, the ensemble-mean radiative rate vanishes, so the right-hand
positivity hypothesis `0 < k_r` fails at the bridged rate.  The composition's
main theorem requires `hvar : 0 < Γ.variance`; this lemma records the excluded
boundary.

  **零方差边界。** 对零均值 Condon 暗态且方差为零的环境，环境平均辐射速率
  为零，因此在桥接速率上右工件的正性假设 `0 < k_r` 失效。主定理要求
  `hvar : 0 < Γ.variance`；本引理记录该被排除的边界。 -/
theorem zeroVariance_boundary
    {M : HTVIB.Model E} {Γ : HTVIB.Environment}
    (hCondon : M.mu0 = 0) (hmean : Γ.mean = 0) (hvar0 : Γ.variance = 0) :
    ensembleRadiativeRate M Γ = 0 ∧ ¬ (0 < ensembleRadiativeRate M Γ) := by
  have hzero : ensembleRadiativeRate M Γ = 0 := by
    rw [ensembleRate_eq_variance hCondon hmean, hvar0, mul_zero]
  exact ⟨hzero, by rw [hzero]; norm_num⟩

/-- Concrete zero-variance boundary: the left witness model on the Dirac
environment at `Q = 0`.

  **具体零方差边界：** 左工件见证模型在 `Q = 0` 的 Dirac 环境上。 -/
theorem diracEnv_boundary :
    ensembleRadiativeRate HTVIB.witnessModel (HTVIB.diracEnv 0) = 0 := by
  rw [ensembleRate_eq_variance HTVIB.witnessModel_condonDark
    (HTVIB.diracEnv_mean 0), HTVIB.diracEnv_variance]
  norm_num [HTVIB.witnessModel]

/-- **Zero-nonradiative boundary.**  When `k_{nr} = 0`, the right-hand quantum
yield equals `1` for every positive radiative rate; the yield then carries no
information about the variance.  This records why the distinguishability
corollary requires `k_{nr} > 0`.

  **零非辐射边界。** 当 `k_{nr} = 0` 时，右工件量子产率对任意正辐射速率都等于
  `1`，产率不再携带方差信息。这记录了区分性推论为何要求 `k_{nr} > 0`。 -/
theorem zeroNonradiative_boundary
    {N0 kr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) :
    PHOTONQY.quantumYield N0 kr 0 = 1 := by
  rw [PHOTONQY.quantumYield_eq_rateRatio hN0 hkr (by norm_num)]
  rw [add_zero, div_self (ne_of_gt hkr)]

/-- At `k_{nr} = 0`, two positive-variance environments with different variances
have equal photon-counting quantum yields, so the variance distinction is not
observable through `Φ` alone.

  **在 `k_{nr} = 0` 时，两个方差不同的正方差环境具有相同的光子计数量子产率，
  因此方差区分仅通过 `Φ` 不可观测。** -/
theorem yield_collapse_at_zero_knr
    {M : HTVIB.Model E} {Γ₁ Γ₂ : HTVIB.Environment} {N0 : ℝ}
    (hCondon : M.mu0 = 0) (hb : M.b ≠ 0)
    (hmean₁ : Γ₁.mean = 0) (hmean₂ : Γ₂.mean = 0)
    (hvar₁ : 0 < Γ₁.variance) (hvar₂ : 0 < Γ₂.variance)
    (hN0 : 0 < N0) :
    PHOTONQY.quantumYield N0 (ensembleRadiativeRate M Γ₁) 0 =
      PHOTONQY.quantumYield N0 (ensembleRadiativeRate M Γ₂) 0 := by
  have hR₁ : 0 < ensembleRadiativeRate M Γ₁ :=
    ensembleRate_pos hCondon hb hmean₁ hvar₁
  have hR₂ : 0 < ensembleRadiativeRate M Γ₂ :=
    ensembleRate_pos hCondon hb hmean₂ hvar₂
  rw [zeroNonradiative_boundary hN0 hR₁, zeroNonradiative_boundary hN0 hR₂]

namespace Witness

/-- The left witness model has ensemble-mean radiative rate `1` on the symmetric
two-point environment.

  左工件见证模型在对称两点环境上的环境平均辐射速率为 `1`。 -/
theorem witness_ensembleRate :
    ensembleRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv = 1 := by
  simpa [ensembleRadiativeRate] using HTVIB.witness_meanRate_twoPoint

/-- The effective-homogeneous-rate bridge holds at `k_r = 1` for the witness
model and environment.

  见证模型与环境在 `k_r = 1` 处满足有效齐次速率桥。 -/
theorem witness_bridge :
    EffectiveRateBridge HTVIB.witnessModel HTVIB.twoPointEnv 1 := by
  unfold EffectiveRateBridge
  rw [witness_ensembleRate]

/-- **Non-empty concrete witness.**  With the left witness model
`(C, μ₀, b) = (1, 0, 1)` in `E = ℝ`, the symmetric two-point environment
(mean `0`, variance `1`), `k_r = 1`, `k_{nr} = 1` and `N₀ = 1`, the relation
gives the bridge `k_r = ⟨kᵣ⟩ = 1`, yield `Φ = 1/2`, lifetime `τ = 1/2`, photon
count `N_γ = 1/2`, and the reconstructions `1 = Φ/τ` and `1 = (1 - Φ)/τ`.

  **非空具体见证。** 取左工件见证模型
  `(C, μ₀, b) = (1, 0, 1)`（`E = ℝ`）、对称两点环境（均值 `0`、方差 `1`）、
  `k_r = 1`、`k_{nr} = 1`、`N₀ = 1`，本关系给出桥
  `k_r = ⟨kᵣ⟩ = 1`、产率 `Φ = 1/2`、寿命 `τ = 1/2`、光子计数 `N_γ = 1/2`，
  以及反演 `1 = Φ/τ` 与 `1 = (1 - Φ)/τ`。 -/
theorem witness_Result :
    EffectiveRateBridge HTVIB.witnessModel HTVIB.twoPointEnv 1 ∧
    0 < ensembleRadiativeRate HTVIB.witnessModel HTVIB.twoPointEnv ∧
    PHOTONQY.quantumYield 1 1 1 = 1 / 2 ∧
    PHOTONQY.lifetime 1 1 = 1 / 2 ∧
    PHOTONQY.photonCount 1 1 1 = 1 / 2 ∧
    (1 : ℝ) = PHOTONQY.quantumYield 1 1 1 / PHOTONQY.lifetime 1 1 ∧
    (1 : ℝ) = (1 - PHOTONQY.quantumYield 1 1 1) / PHOTONQY.lifetime 1 1 := by
  have hCondon : HTVIB.witnessModel.mu0 = 0 := HTVIB.witnessModel_condonDark
  have hb : HTVIB.witnessModel.b ≠ 0 := HTVIB.witnessModel_b_ne_zero
  have hmean : HTVIB.twoPointEnv.mean = 0 := HTVIB.twoPointEnv_mean
  have hvar : 0 < HTVIB.twoPointEnv.variance := by
    rw [HTVIB.twoPointEnv_variance]
    norm_num
  have hbridge : EffectiveRateBridge HTVIB.witnessModel HTVIB.twoPointEnv 1 :=
    witness_bridge
  have h := Result (M := HTVIB.witnessModel) (Γ := HTVIB.twoPointEnv)
    (N0 := 1) (kr := 1) (knr := 1) hCondon hb hmean hvar (by norm_num)
    (by norm_num) hbridge
  obtain ⟨hrate, hpos, hyield, hyieldComposed, hlife, hcount, hkrrec, hknrrec⟩ := h
  refine ⟨hbridge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_ensembleRate]
    norm_num
  · rw [hyield]
    norm_num
  · rw [hlife]
    norm_num
  · rw [hcount]
    norm_num
  · rw [hyield, hlife]
    norm_num
  · rw [hyield, hlife]
    norm_num

end Witness

end

end ChemRelation
