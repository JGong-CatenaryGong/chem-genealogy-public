/-
  ChemLean relation — TH-000241 (Herzberg–Teller Non-Condon Radiative
  Activation of a Dark State) vs TH-000232 (Photon-Counting Quantum Yield of a
  Single Prompt Emitting State).

  Bridge layer / 桥接层.

  [English] The left theory TH-000241 defines a first-order transition-dipole
  model `HTVIB.Model E` with fixed `(C, μ₀, b)`, an environment
  `HTVIB.Environment` carrying a probability measure `μ` with finite first and
  second moments, and the environment-dependent radiative rate
  `HTVIB.Model.radiativeRate M Q = C ‖μ(Q)‖²`.  The right theory TH-000232
  describes one homogeneous prompt emitting state with initial population `N₀`,
  constant radiative rate `k_r`, nonradiative rate `k_{nr}`, and quantum yield
  `PHOTONQY.quantumYield N₀ k_r k_{nr}`.

  The bridge below records the symbol dictionary: the homogeneous rate `k_r` of
  the right theory is identified with the ensemble-mean radiative rate
  `ensembleRadiativeRate M Γ = ∫ k_r(Q) dμ` of the left theory, and the right
  theory's nonradiative channel is an added homogeneous parameter `k_{nr}` with
  no counterpart in the left theory.  The identification of the ensemble-mean
  rate with a homogeneous rate is the explicit bridge premise
  `EffectiveRateBridge`; it is not derived from either accepted artifact.  The
  variance form `varianceRate M Γ = C ‖b‖² σ²` and the composed yield
  `composedYield M Γ k_{nr}` are symbol mappings used by the relation.

  [中文] 左工件 TH-000241 定义一阶跃迁偶极模型 `HTVIB.Model E`（固定
  `(C, μ₀, b)`）、带有限一阶与二阶矩概率测度 `μ` 的环境
  `HTVIB.Environment`，以及依赖环境的辐射速率
  `HTVIB.Model.radiativeRate M Q = C ‖μ(Q)‖²`。右工件 TH-000232 描述单一均质
  瞬时发光态，初值 `N₀`、常数辐射速率 `k_r`、非辐射速率 `k_{nr}`，并定义量子
  产率 `PHOTONQY.quantumYield N₀ k_r k_{nr}`。

  下方桥记录符号字典：右工件的齐次速率 `k_r` 识别为左工件的系综平均辐射速率
  `ensembleRadiativeRate M Γ = ∫ k_r(Q) dμ`；右工件的非辐射通道则是左工件没有
  对应物的新增齐次参数 `k_{nr}`。把系综平均速率认同为齐次速率是显式桥前提
  `EffectiveRateBridge`，它不由任一方已接受工件推出。方差形式
  `varianceRate M Γ = C ‖b‖² σ²` 与复合产率 `composedYield M Γ k_{nr}` 是关系
  使用的符号映射。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Symbol mapping (ensemble radiative rate).**  The environment mean of the
left-hand first-order radiative rate,
`⟨kᵣ⟩ = ∫ kᵣ(Q) dμ`.

  **符号映射（系综辐射速率）。** 左工件一阶辐射速率关于环境的均值
  `⟨kᵣ⟩ = ∫ kᵣ(Q) dμ`。 -/
def ensembleRadiativeRate (M : HTVIB.Model E) (Γ : HTVIB.Environment) : ℝ :=
  ∫ q, M.radiativeRate q ∂Γ.μ

/-- **Symbol mapping (variance form).**  The left-hand Condon-dark second
moment factor `C ‖b‖² σ²` that appears in the relation's yield formula.

  **符号映射（方差形式）。** 关系产率公式中出现的左工件 Condon 暗态二阶矩因子
  `C ‖b‖² σ²`。 -/
def varianceRate (M : HTVIB.Model E) (Γ : HTVIB.Environment) : ℝ :=
  M.C * ‖M.b‖ ^ 2 * Γ.variance

/-- **Bridge premise (effective homogeneous rate).**  The right-hand homogeneous
radiative rate `k_r` equals the left-hand environment-mean radiative rate.  This
is the mean-field/effective-state bridge of the relation; it is retained as an
explicit hypothesis, not derived from either artifact.

  **桥前提（有效齐次速率）。** 右工件齐次辐射速率 `k_r` 等于左工件环境平均
  辐射速率。这是本关系的平均场/有效态桥；它作为显式假设保留，不由任一工件
  推出。 -/
def EffectiveRateBridge (M : HTVIB.Model E) (Γ : HTVIB.Environment) (kr : ℝ) : Prop :=
  kr = ensembleRadiativeRate M Γ

/-- **Symbol mapping (bridge in variance form).**  The equality of the
right-hand homogeneous rate with the left-hand factor `C ‖b‖² σ²`.

  **符号映射（方差的桥形式）。** 右工件齐次速率等于左工件因子 `C ‖b‖² σ²`
  的等式。 -/
def EffectiveRateFormula (M : HTVIB.Model E) (Γ : HTVIB.Environment) (kr : ℝ) : Prop :=
  kr = varianceRate M Γ

/-- **Symbol mapping (composed quantum yield).**  The photon-counting quantum
yield predicted for the effective single state, expressed through the left-hand
variance factor and the right-hand homogeneous nonradiative rate,
`C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`.

  **符号映射（复合量子产率）。** 有效单态的计数量子产率，用左工件方差因子与右
  工件齐次非辐射速率表示为 `C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`。 -/
def composedYield (M : HTVIB.Model E) (Γ : HTVIB.Environment) (knr : ℝ) : ℝ :=
  varianceRate M Γ / (varianceRate M Γ + knr)

end

end ChemRelation
