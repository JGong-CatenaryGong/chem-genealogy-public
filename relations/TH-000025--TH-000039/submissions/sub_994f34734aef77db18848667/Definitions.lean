/-
  ChemRelation — 关系工件 / relation artifact
  TH-000025 (Einstein A/B Coefficient Detailed-Balance Relation, Einstein 系数细平衡关系)
    × TH-000039 (Stokes Shift, Stokes 位移)

  Definitions.lean — 共享模式、符号映射与桥前提 /
                      the shared schema, the symbol mapping and the bridge premises

  【中文】本模块只放定义：两卡共用的"两点差分"模式（逐点公共偏移下的差分不变
  性、仿射读数两点差分、对数比值），把两侧主量嵌入该模式的载体（左卡的对数读数
  对、右卡的竖直能隙及其斜率与截距），以及桥前提名单。实质结论（两卡主定理都是
  同一模式的实例、两个补偿群不同、具体见证）在 `Statements.lean` 中证明。

  [English] This module contains definitions only: the two-point-difference
  schema shared by the two cards (invariance of a two-point difference under a
  common pointwise offset, the two-point difference of an affine reading, and
  the logarithmic ratio), the carriers that embed each side's main quantity into
  that schema (the left card's pair of logarithmic readings; the right card's
  vertical gap together with its slope and intercept), and the list of bridge
  premises. The substantive results (both cards' main theorems are instances of
  the same schema, the two compensation groups differ, concrete witnesses) are
  proved in `Statements.lean`.

  说明 / Note：本模块不引入任何新的物理假设，也不做单位换算；两侧的量纲约定
  各自沿用其已接受工件的 `QuantityConvention`（见 `report.json` 的
  `assumption_compatibility`）。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-! ## 1. 共享模式 / the shared schema -/

/-- 【中文】仿射读数：斜率 `slope`、截距 `intercept` 的一次读数 `q ↦ slope*q + intercept`。
截距在这里扮演"规范零点"，即两卡各自那个不被观测到的公共部分。

[English] An affine reading with slope `slope` and intercept `intercept`,
`q ↦ slope*q + intercept`.  The intercept plays the role of the gauge zero, i.e.
the common part that neither card observes. -/
def affineReading (slope intercept : ℝ) : ℝ → ℝ := fun q => slope * q + intercept

/-- 【中文】两点差分：同一读数在两个构型上的差。这是两卡共同的"补偿后观测量"。

[English] The two-point difference: the difference of one reading at two
configurations.  This is the "compensated observable" shared by the two cards. -/
def twoPointDiff (g : ℝ → ℝ) (qA qE : ℝ) : ℝ := g qA - g qE

/-- 【中文】对数比值：一对正系数在 log 坐标下的两点差分，`log B12 - log B21`。

[English] The logarithmic ratio: the two-point difference of a pair of positive
coefficients in log coordinates, `log B12 - log B21`. -/
def logRatio (B12 B21 : ℝ) : ℝ := Real.log B12 - Real.log B21

/-! ## 2. 两侧主量的载体 / carriers of the two sides' main quantities -/

/-- 【中文】左卡（Einstein 细平衡）的读数对：两个 B 系数在对数坐标下的值。
细平衡是这对读数的差与简并度读数对之差相等的条件（见 `Statements.lean`
的 `detailedBalance_iff_logRatio`）。

[English] The left card's (Einstein detailed balance) pair of readings: the two B
coefficients in log coordinates.  Detailed balance is the condition that the
difference of this pair equals the difference of the degeneracy pair (see
`detailedBalance_iff_logRatio` in `Statements.lean`). -/
def logBCoefficients (B12 B21 : ℝ) : ℝ × ℝ := (Real.log B12, Real.log B21)

/-- 【中文】右卡（Stokes 位移）的竖直能隙作为核坐标 `q` 的函数，逐字复用右卡接口
的 `StokesShift.verticalGap`、`StokesShift.groundSurface`、`StokesShift.excitedSurface`。

[English] The right card's (Stokes shift) vertical gap as a function of the
nuclear coordinate `q`, reusing the right interface's `StokesShift.verticalGap`,
`StokesShift.groundSurface` and `StokesShift.excitedSurface` verbatim. -/
def gapFun (lam e00 : ℝ) : ℝ → ℝ :=
  fun q => StokesShift.verticalGap (StokesShift.groundSurface lam)
    (StokesShift.excitedSurface lam e00) q

/-- 【中文】该能隙的斜率 `-2λ`：Stokes 位移的真正载体。

[English] The slope of that gap, `-2λ`: the actual carrier of the Stokes shift. -/
def gapSlope (lam : ℝ) : ℝ := -2 * lam

/-- 【中文】该能隙在 `q = 0` 处的截距 `λ + e₀₀`：右卡的两个"规范量"（重组能 λ 与
0–0 能 `e00`）都活在这个截距里，而位移与它无关。

[English] The intercept of that gap at `q = 0`, `λ + e₀₀`: both of the right
card's gauge quantities (the reorganisation energy λ and the 0–0 energy `e00`)
live in this intercept, while the shift does not depend on it. -/
def gapIntercept (lam e00 : ℝ) : ℝ := lam + e00

/-- 【中文】右卡的读数对：吸收构型 `q = 0` 与发射构型 `q = 1` 上的竖直能隙。

[English] The right card's pair of readings: the vertical gap at the absorption
configuration `q = 0` and at the emission configuration `q = 1`. -/
def gapPair (lam e00 : ℝ) : ℝ × ℝ := (gapFun lam e00 0, gapFun lam e00 1)

/-! ## 3. 桥前提 / bridge premises -/

/-- 【中文】本工件的桥前提名单（与 `report.json` 的 `bridge_premises` 一一对应）：
`sharedSchema`（两侧主量都是同一"两点差分"模式的实例）、`logGauge`（左卡的乘性
标度在对数坐标下就是加性偏移）、`energyGauge`（右卡的 `e00` 只进入能隙截距）、
`noPhysicalBridge`（不声称任何把 B 系数与势能面能量联系起来的量纲桥）。

[English] The bridge premises of this artifact (one-to-one with
`bridge_premises` in `report.json`): `sharedSchema` (both main quantities are
instances of one two-point-difference schema), `logGauge` (the left card's
multiplicative scale is an additive offset in log coordinates), `energyGauge`
(the right card's `e00` only enters the gap intercept), and `noPhysicalBridge`
(no dimensionful bridge between B coefficients and surface energies is
claimed). -/
inductive BridgePremise where
  | sharedSchema
  | logGauge
  | energyGauge
  | noPhysicalBridge
  deriving DecidableEq, Repr

/-- 【中文】每个桥前提在 Lean 工件中的落点：是定义、引理还是范围声明。

[English] Where each bridge premise lands in the Lean artifact: a definition, a
lemma or a scope declaration. -/
def BridgePremise.landing : BridgePremise → String
  | .sharedSchema =>
      "theorem ChemRelation.twoPointDiff_offset / ChemRelation.twoPointDiff_affine"
  | .logGauge =>
      "theorem ChemRelation.log_mul_eq_offset + ChemRelation.logRatio_scale (hypotheses 0 < c, 0 < B12, 0 < B21)"
  | .energyGauge =>
      "definition ChemRelation.gapIntercept + theorem ChemRelation.gapFun_eq_affine / ChemRelation.stokesShift_eq_schema"
  | .noPhysicalBridge =>
      "scope declaration: no dimensionful identification of B coefficients with surface energies occurs anywhere in this artifact"

/-- 【中文】左卡的量纲约定（原样转引）：B 系数带 `m^3 J^-1 s^-2`，简并度无量纲。

[English] The left card's unit convention (quoted unchanged): the B coefficients
carry `m^3 J^-1 s^-2` and the degeneracies are dimensionless. -/
def leftUnitConvention : QuantityConvention := Einstein.einsteinBConvention

/-- 【中文】右卡的量纲约定（原样转引）：所有能量共用一个相干能量单位，`q` 无量纲、
错位量为 1。

[English] The right card's unit convention (quoted unchanged): all energies share
one coherent energy unit, `q` is dimensionless with unit displacement. -/
def rightUnitConvention : QuantityConvention := StokesShift.stokesConvention

end

end ChemRelation
