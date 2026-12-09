/-
  ChemRelation — 关系工件 / relation artifact
  TH-000038 (Stern–Volmer Quenching, Stern–Volmer 猝灭理论)
    × TH-000166 (Beer–Lambert Absorption Law and Absorbance Additivity)

  Definitions.lean — 桥前提与符号映射 / bridge premises and symbol mapping

  【中文】本模块只放定义：符号映射（两卡的浓度变量、两个共享 kernel 仿射响应、
  内滤因子与表观比值）、桥前提名单，以及一个"测量强度→表观比值"的模型定义。
  实质内容（内滤效应下的条件组合恒等式、光学薄极限、严格放大与排除点）在
  `Statements.lean` 中证明。

  [English] This module contains definitions only: the symbol mappings (the two
  cards' concentration variables, the two shared-kernel affine responses, the
  inner-filter factor and the apparent ratio), the list of bridge premises, and
  the measurement model that turns an intensity reading into an apparent ratio.
  The substantive content (the conditional-composition identity under inner
  filtering, its optically thin limit, the strict inflation and the exclusion
  point) is proved in `Statements.lean`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-! ## Symbol mapping / 符号映射 -/

/-- 【中文】符号映射（BP1）：Stern–Volmer 卡的猝灭剂浓度 `q` 与 Beer–Lambert 卡的
分析物浓度 `C` 是同一个实数——桥前提是"猝灭剂就是激发波长下唯一的吸收体"。

[English] Symbol mapping (BP1): the quencher concentration `q` of the Stern–Volmer
card and the analyte concentration `C` of the Beer–Lambert card are the same real
number; the bridge premise is that the quencher is the only absorber at the
excitation wavelength. -/
def analyteConcentration (q : ℝ) : ℝ := q

/-- 【中文】左侧响应在共享 kernel 中的载体：Stern–Volmer 仿射响应（截距 1、
斜率 `K_SV = kq/k0`），即左卡 `sternVolmerResponse`。

[English] Carrier of the left response in the shared kernel: the Stern–Volmer
affine response (intercept 1, slope `K_SV = kq/k0`), i.e. the left card's
`sternVolmerResponse`. -/
def svLine (k0 kq : ℝ) : AffineResponse :=
  SternVolmer.sternVolmerResponse k0 kq

/-- 【中文】右侧响应在共享 kernel 中的载体：Beer–Lambert 仿射响应（截距 0、
斜率 `ε·b`），即 kernel 接口的 `toAffineResponse`。

[English] Carrier of the right response in the shared kernel: the Beer–Lambert
affine response (intercept 0, slope `ε·b`), i.e. the kernel interface's
`toAffineResponse`. -/
def blLine (B : BeerLambertInterface) : AffineResponse :=
  B.toAffineResponse

/-- 【中文】内滤因子 `10^A`：光程上样品对激发光的衰减使观测到的荧光强度除以
透射比 `T = 10^{-A}`，等价于把表观比值乘以 `10^A`。

[English] Inner-filter factor `10^A`: attenuation of the excitation beam over the
path divides the observed fluorescence by the transmittance `T = 10^{-A}`,
equivalently it multiplies the apparent ratio by `10^A`. -/
def innerFilterFactor (A : ℝ) : ℝ :=
  (10 : ℝ) ^ A

/-- 【中文】表观（未做内滤校正的）Stern–Volmer 比值：测量强度被透射比 `T` 衰减
后，直接按 `I0/I` 读数得到的比值等于 `sternVolmerRatio / T`。

[English] Apparent (uncorrected) Stern–Volmer ratio: with the detected intensity
attenuated by the transmittance `T`, reading `I0/I` directly from the measured
intensities gives `sternVolmerRatio / T`. -/
def observedRatio (k0 kq q T : ℝ) : ℝ :=
  SternVolmer.sternVolmerRatio k0 kq q / T

/-- 【中文】固定几何下的测量模型（BP3）：入射功率 `P0`、透射功率 `PT`、猝灭剂浓度
`q` 时探测到的荧光强度为 `I0 * (PT/P0) / sternVolmerRatio`，即"本征动态猝灭发射
乘以激发光透射比"。

[English] Measurement model at fixed geometry (BP3): at incident power `P0`,
transmitted power `PT` and quencher concentration `q`, the detected fluorescence
is `I0 * (PT/P0) / sternVolmerRatio`, i.e. the intrinsic dynamically quenched
emission multiplied by the excitation transmittance. -/
def measuredIntensity (I0 k0 kq q P0 PT : ℝ) : ℝ :=
  I0 * (PT / P0) / SternVolmer.sternVolmerRatio k0 kq q

/-! ## Bridge premises / 桥前提 -/

/-- 【中文】桥前提名单（与 `report.json` 的 `bridge_premises` 一一对应）：
`sameConcentration`（BP1，同一浓度变量）、`excitationAbsorption`（BP2，猝灭剂在
激发波长下按 Beer–Lambert 衰减激发光）、`fixedGeometry`（BP3，固定几何下探测强度
正比于激发光透射比）、`modelIntersection`（BP4，两卡假设同时成立）。

[English] The bridge premises (one-to-one with `bridge_premises` in
`report.json`): `sameConcentration` (BP1, one concentration variable),
`excitationAbsorption` (BP2, the quencher attenuates the excitation beam by
Beer–Lambert), `fixedGeometry` (BP3, detected intensity is proportional to the
excitation transmittance at fixed geometry), `modelIntersection` (BP4, both
cards' assumptions hold simultaneously). -/
inductive BridgePremise where
  | sameConcentration
  | excitationAbsorption
  | fixedGeometry
  | modelIntersection
  deriving DecidableEq, Repr

/-- 【中文】每个桥前提在 Lean 工件中的落点：是定义、假设还是约定。

[English] Where each bridge premise lands in the Lean artifact: a definition, a
hypothesis or a convention. -/
def BridgePremise.landing : BridgePremise → String
  | .sameConcentration =>
      "definition ChemRelation.analyteConcentration (q ↦ C, same real number)"
  | .excitationAbsorption =>
      "hypothesis Beer.attenuationLaw P (α * q) b (with α = ε ln 10) in ChemRelation.Result"
  | .fixedGeometry =>
      "definition ChemRelation.measuredIntensity / ChemRelation.observedRatio"
  | .modelIntersection =>
      "hypotheses 0 ≤ α, 0 < b, 0 < P 0, k0 ≠ 0 in ChemRelation.Result"

/-! ## Definitional readings of the two cards in the shared kernel -/

/-- 【中文】左卡在共享 kernel 中的读法：`(svLine k0 kq).response q = 1 + K_SV * q`。

[English] Reading of the left card in the shared kernel:
`(svLine k0 kq).response q = 1 + K_SV * q`. -/
theorem svLine_response (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    (svLine k0 kq).response q = 1 + SternVolmer.sternVolmerConstant k0 kq * q := by
  unfold svLine
  rw [← SternVolmer.ratio_eq_response k0 kq q hk0,
    SternVolmer.ratio_eq_one_add k0 kq q hk0]

/-- 【中文】右卡在共享 kernel 中的读法：`(blLine B).response C = B.absorbance C`。

[English] Reading of the right card in the shared kernel:
`(blLine B).response C = B.absorbance C`. -/
theorem blLine_response (B : BeerLambertInterface) (C : ℝ) :
    (blLine B).response C = B.absorbance C := by
  unfold blLine
  exact (BeerLambertInterface.absorbance_eq_affine B C).symm

/-- 【中文】符号映射的斜率读数：左侧斜率是 `K_SV`，右侧斜率是 `ε·b`。

[English] Slope readings of the symbol mapping: the left slope is `K_SV`, the
right slope is `ε·b`. -/
theorem svLine_slope (k0 kq : ℝ) :
    (svLine k0 kq).slope = SternVolmer.sternVolmerConstant k0 kq := rfl

/-- 【中文】右卡斜率的定义展开。

[English] Definitional unfolding of the right slope. -/
theorem blLine_slope (B : BeerLambertInterface) :
    (blLine B).slope = B.molarAbsorptivity * B.pathLength := rfl

end

end ChemRelation
