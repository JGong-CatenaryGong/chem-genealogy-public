/-
  Statements and non-empty concrete witnesses for the relation between
  TH-000241 (Herzberg–Teller Non-Condon Radiative Activation of a Dark State)
  and TH-000240 (Two-Site Frenkel Exciton Bright and Dark State Selection).

  TH-000241 与 TH-000240 关系的声明与非空具体见证。
-/
import Proofs

set_option linter.unusedVariables false

noncomputable section

namespace ChemRelation

open MeasureTheory

/-- **Primary relation declaration.**  Conditional composition, under the
explicit bridge premise `ChemRelation.bridgePremise`, of the right-hand
parallel-dipole Frenkel selection rules and radiative rates with the left-hand
first-order Herzberg–Teller Condon-dark activation and ensemble-average
results.

**主关系声明。** 在显式桥前提 `ChemRelation.bridgePremise` 下，将右工件
平行偶极 Frenkel 选择定则与辐射速率同左工件一阶 Herzberg–Teller Condon 暗态
激活与系综平均结果条件组合。 -/
theorem Result
    (Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole)
    (hbridge : bridgePremise Mplus Mminus κ μ)
    (Γ₁ Γ₂ : HTVIB.Environment) (Q : ℝ) :
    ResultStatement Mplus Mminus κ μ Γ₁ Γ₂ Q :=
  result Mplus Mminus κ μ hbridge Γ₁ Γ₂ Q

namespace Witness

/-- Concrete nonzero Herzberg–Teller derivative, the right unit dipole
`witnessDipole = (1, 0, 0)` embedded in `EuclideanSpace ℝ (Fin 3)`.

具体非零 Herzberg–Teller 导数：右工件单位偶极 `witnessDipole = (1,0,0)`
嵌入 `EuclideanSpace ℝ (Fin 3)`。 -/
def witnessB : EuclideanSpace ℝ (Fin 3) :=
  euclid FRENKEL2.witnessDipole

/-- The `+` (bright) aligned left model: `C = 3`, `μ₀ = euclid μ_+`,
`b = witnessB`.

左 `+`（亮态）对齐模型：`C = 3`、`μ₀ = euclid μ_+`、`b = witnessB`。 -/
def witnessModelPlus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)) where
  C := 3
  C_pos := by norm_num
  mu0 := euclid (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole)
  b := witnessB

/-- The `-` (dark) aligned left model: `C = 3`, `μ₀ = euclid μ_- = 0`,
`b = witnessB`.

左 `-`（暗态）对齐模型：`C = 3`、`μ₀ = euclid μ_- = 0`、`b = witnessB`。 -/
def witnessModelMinus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)) where
  C := 3
  C_pos := by norm_num
  mu0 := euclid (FRENKEL2.muMinus FRENKEL2.witnessDipole FRENKEL2.witnessDipole)
  b := witnessB

/-- The witness bridge: both models have `C = 3` and share `b = witnessB`,
with `μ₀` aligned to `μ_+` and `μ_-`.

见证桥：两个模型均有 `C = 3` 并共享 `b = witnessB`，`μ₀` 分别对齐 `μ_+` 与
`μ_-`。 -/
theorem witness_bridge :
    bridgePremise witnessModelPlus witnessModelMinus 3 FRENKEL2.witnessDipole := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witnessB_normSq : ‖witnessB‖ ^ 2 = 1 := by
  unfold witnessB
  rw [norm_sq_euclid]
  exact FRENKEL2.witnessDipole_normSq

theorem witnessB_ne_zero : witnessB ≠ 0 := by
  intro h
  have hsq : ‖witnessB‖ ^ 2 = 0 := by rw [h]; simp
  rw [witnessB_normSq] at hsq
  norm_num at hsq

theorem witnessModelMinus_mu0 : witnessModelMinus.mu0 = 0 := by
  unfold witnessModelMinus
  exact euclid_muMinus_parallel FRENKEL2.witnessDipole

theorem witnessModelMinus_condonDark : witnessModelMinus.IsCondonDark :=
  witnessModelMinus_mu0

/-- The Condon-dark rate formula on the witness dark model:
`k_r(Q) = 3 Q²`.

见证暗模型上的 Condon 暗态速率公式：`k_r(Q) = 3 Q²`。 -/
theorem witness_minus_rate (Q : ℝ) :
    witnessModelMinus.radiativeRate Q = 3 * Q ^ 2 := by
  rw [HTVIB.rate_of_condonDark witnessModelMinus witnessModelMinus_mu0 Q]
  change (3 : ℝ) * ‖witnessB‖ ^ 2 * Q ^ 2 = 3 * Q ^ 2
  rw [witnessB_normSq]
  ring

/-- Non-empty concrete witness: the primary relation instantiated at
`κ = 3`, `μ = witnessDipole`, `Γ₁ = twoPointEnv` (mean `0`, variance `1`),
`Γ₂ = diracEnv 0` (mean `0`, variance `0`), `Q = 1`.

非空具体见证：把主关系在 `κ = 3`、`μ = witnessDipole`、
`Γ₁ = twoPointEnv`（均值 `0`、方差 `1`）、`Γ₂ = diracEnv 0`（均值 `0`、
方差 `0`）、`Q = 1` 上实例化。 -/
theorem witness_Result :
    ResultStatement witnessModelPlus witnessModelMinus 3 FRENKEL2.witnessDipole
      HTVIB.twoPointEnv (HTVIB.diracEnv 0) 1 :=
  Result witnessModelPlus witnessModelMinus 3 FRENKEL2.witnessDipole witness_bridge
    HTVIB.twoPointEnv (HTVIB.diracEnv 0) 1

/-- Explicit numerical non-triviality checks at the witness point:
right bright `|μ_+|² = 2`, `|μ_-|² = 0`, right rates
`k_rad(μ_+) = 6 = 2 × 3`, `k_rad(μ_-) = 0`; left `Q = 0` bright rate `6`,
dark rate `0`; left dark rates at `Q = 1` and `Q = 2` are `3` and `12`;
zero-mean environment mean rates are `0` (Dirac at `0`) and `3`
(two-point variance `1`).

见证点处的显式数值非平凡性检验：右亮态 `|μ_+|²=2`、`|μ_-|²=0`，右速率
`k_rad(μ_+)=6=2×3`、`k_rad(μ_-)=0`；左 `Q=0` 亮态速率 `6`、暗态速率 `0`；
左暗态在 `Q=1`、`Q=2` 的速率分别为 `3`、`12`；零均值环境的平均速率为
`0`（`0` 处 Dirac）与 `3`（两点分布，方差 `1`）。 -/
theorem witness_values :
    FRENKEL2.dipoleNormSq (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 2 ∧
    FRENKEL2.dipoleNormSq (FRENKEL2.muMinus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 0 ∧
    FRENKEL2.radiativeRate 3 (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 6 ∧
    FRENKEL2.radiativeRate 3 (FRENKEL2.muMinus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 0 ∧
    FRENKEL2.monomerRate 3 FRENKEL2.witnessDipole = 3 ∧
    witnessModelPlus.radiativeRate 0 = 6 ∧
    witnessModelMinus.radiativeRate 0 = 0 ∧
    witnessModelMinus.radiativeRate 1 = 3 ∧
    witnessModelMinus.radiativeRate 2 = 12 ∧
    ∫ q, witnessModelMinus.radiativeRate q ∂(HTVIB.diracEnv 0).μ = 0 ∧
    ∫ q, witnessModelMinus.radiativeRate q ∂HTVIB.twoPointEnv.μ = 3 ∧
    (HTVIB.diracEnv 0).variance ≠ HTVIB.twoPointEnv.variance := by
  have hright := FRENKEL2.witness_parallel_values
  have hrad := FRENKEL2.witness_radiative_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [FRENKEL2.witnessDipole_normSq] using hright.1
  · simpa [FRENKEL2.witnessDipole_normSq] using hright.2
  · exact hrad.1
  · exact hrad.2.1
  · exact hrad.2.2
  · have h := rate_at_zero_eq_right witnessModelPlus 3
        (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) rfl rfl
    rw [h]
    exact hrad.1
  · rw [witness_minus_rate 0]
    norm_num
  · rw [witness_minus_rate 1]
    norm_num
  · rw [witness_minus_rate 2]
    norm_num
  · rw [HTVIB.meanRate_eq_variance witnessModelMinus witnessModelMinus_mu0
        (HTVIB.diracEnv 0) (HTVIB.diracEnv_mean 0), HTVIB.diracEnv_variance 0]
    simp [witnessModelMinus]
  · rw [HTVIB.meanRate_eq_variance witnessModelMinus witnessModelMinus_mu0
        HTVIB.twoPointEnv HTVIB.twoPointEnv_mean, HTVIB.twoPointEnv_variance]
    change 3 * ‖witnessB‖ ^ 2 * 1 = 3
    rw [witnessB_normSq]
    norm_num
  · rw [HTVIB.diracEnv_variance 0, HTVIB.twoPointEnv_variance]
    norm_num

/-- Boundary witness: the bridge premise is a genuine extra premise.  With the
same witness models and dipole but `κ = 1`, the bridge fails because the left
constant is `3 ≠ 1`; the left `Q = 0` bright rate is `6` while the right rate
at `κ = 1` is `2`, so the two sides are distinguishable when the bridge fails.

边界见证：桥前提是真正的额外前提。取同一见证模型与偶极但 `κ=1`，由于左常数
为 `3≠1` 桥前提失败；左 `Q=0` 亮态速率为 `6`，而右在 `κ=1` 时速率为 `2`，
因此桥失效时两侧可区分。 -/
theorem boundary_bridge_fails :
    ¬ bridgePremise witnessModelPlus witnessModelMinus 1 FRENKEL2.witnessDipole ∧
    witnessModelPlus.radiativeRate 0 = 6 ∧
    FRENKEL2.radiativeRate 1
        (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 2 ∧
    (6 : ℝ) ≠ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hC : witnessModelPlus.C = 1 := h.1
    norm_num [witnessModelPlus] at hC
  · have h := rate_at_zero_eq_right witnessModelPlus 3
        (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) rfl rfl
    rw [h]
    exact FRENKEL2.witness_radiative_values.1
  · unfold FRENKEL2.radiativeRate
    rw [FRENKEL2.dipoleNormSq_muPlus_parallel, FRENKEL2.witnessDipole_normSq]
    norm_num
  · norm_num

/-- Boundary/distinguishability witness: the right fixed-geometry parallel dark
state has zero rate, while the aligned left Herzberg–Teller model at `Q = 1`
and its zero-mean two-point environmental average are strictly positive
(`3 > 0`).  Hence the two theories are not model- or result-equivalent: they
predict different dark-channel rates whenever the nuclear coordinate is active
or fluctuates.

边界/可区分性见证：右工件固定几何平行暗态速率为零，而对齐的左
Herzberg–Teller 模型在 `Q=1` 及其零均值两点环境平均严格为正（`3>0`）。
因此两理论既非模型内等价也非结果等价：只要核坐标被激活或涨落，它们对暗通道
速率给出不同预测。 -/
theorem boundary_dark_activation :
    FRENKEL2.radiativeRate 3
        (FRENKEL2.muMinus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 0 ∧
    witnessModelMinus.radiativeRate 1 = 3 ∧
    0 < witnessModelMinus.radiativeRate 1 ∧
    ∫ q, witnessModelMinus.radiativeRate q ∂HTVIB.twoPointEnv.μ = 3 ∧
    (0 : ℝ) ≠ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact FRENKEL2.witness_radiative_values.2.1
  · rw [witness_minus_rate 1]
    norm_num
  · rw [witness_minus_rate 1]
    norm_num
  · rw [HTVIB.meanRate_eq_variance witnessModelMinus witnessModelMinus_mu0
        HTVIB.twoPointEnv HTVIB.twoPointEnv_mean, HTVIB.twoPointEnv_variance]
    change 3 * ‖witnessB‖ ^ 2 * 1 = 3
    rw [witnessB_normSq]
    norm_num
  · norm_num

/-- Antiparallel witness: with `μ = witnessDipole`, the antiparallel dark
state `μ_+^{anti} = 0` gives a Condon-dark left model whose rate at `Q = 1`
is `3 > 0`, while the right antiparallel dark rate vanishes and the
antiparallel bright rate is `6 = 2 × 3`.

反平行见证：取 `μ = witnessDipole`，反平行暗态 `μ_+^{anti}=0` 给出 Condon
暗态左模型，其在 `Q=1` 的速率为 `3>0`；右反平行暗态速率为零，亮态速率为
`6=2×3`。 -/
def witnessModelAntiDark : HTVIB.Model (EuclideanSpace ℝ (Fin 3)) where
  C := 3
  C_pos := by norm_num
  mu0 := euclid (FRENKEL2.muPlus FRENKEL2.witnessDipole (-FRENKEL2.witnessDipole))
  b := witnessB

def witnessModelAntiBright : HTVIB.Model (EuclideanSpace ℝ (Fin 3)) where
  C := 3
  C_pos := by norm_num
  mu0 := euclid (FRENKEL2.muMinus FRENKEL2.witnessDipole (-FRENKEL2.witnessDipole))
  b := witnessB

theorem witness_antiparallel :
    FRENKEL2.radiativeRate 3
        (FRENKEL2.muPlus FRENKEL2.witnessDipole (-FRENKEL2.witnessDipole)) = 0 ∧
    witnessModelAntiDark.radiativeRate 0 = 0 ∧
    witnessModelAntiDark.radiativeRate 1 = 3 ∧
    witnessModelAntiBright.radiativeRate 0 = 6 := by
  have h := result_antiparallel witnessModelAntiDark witnessModelAntiBright 3
    FRENKEL2.witnessDipole rfl rfl rfl rfl 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.2.1.1
  · exact h.2.2.2.1
  · rw [h.2.2.2.2.2.1]
    change 3 * ‖witnessB‖ ^ 2 * (1 : ℝ) ^ 2 = 3
    rw [witnessB_normSq]
    norm_num
  · rw [h.2.2.2.2.1]
    have hm : FRENKEL2.monomerRate 3 FRENKEL2.witnessDipole = 3 :=
      FRENKEL2.witness_radiative_values.2.2
    rw [hm]
    norm_num

end Witness

end ChemRelation
