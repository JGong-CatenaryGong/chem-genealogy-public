import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 关系定义：线性扫描 LZ 实现与交叉点能隙桥 / Relation definitions: linear-sweep LZ realization and crossing-gap bridge

【中文】本模块不修改两端接口，只定义本关系显式引入的公共模型和桥对象。

左端 TH-000253 的 Landau–Zener 横截使用参数 `V`（电子耦合）、`alpha`（透热能量差
`E₁-E₂` 的扫描速率）和 `hbar`；右端 TH-000235 的静态二态 Hamiltonian 由
`a(q)`、`b(q)`、`d(q)` 给出，绝热能隙为
`ΔE(q)=√((a(q)-d(q))²+4b(q)²)`。

本关系取如下线性扫描实现：核坐标空间取 `Q=ℝ`，把坐标 `q` 解释为扫描参数，
取
* `sweepA alpha q = alpha * q / 2`，
* `sweepB V q = V`，
* `sweepD alpha q = -alpha * q / 2`。

于是 `a(q)-d(q)=alpha*q`、`b(q)=V`，交叉点（透热能量相等处）为 `q=0`。
`ChemRelation.crossingGap V alpha` 是右端绝热能隙在交叉点的值；
`ChemRelation.lzExponentOfGap hbar alpha Δ` 是以交叉点能隙表示左端 LZ 指数的关系层
函数；`ChemRelation.funnelHazardOfGap` 是以交叉点能隙表示的漏斗风险率；
`ChemRelation.sweepSeam` 是右端 CI 缝在该实现中的像；
`ChemRelation.LinearSweepBridge` 显式保留左端参数条件 `V≠0`、`ħ>0`、`|α|>0`、`ν>0`。

这些只是本关系在候选空间内的实现与符号映射，不是任一端理论卡的声明，也不声称一般
AIE 体系的动力学必然由该线性扫描实现。

[English] This module leaves both endpoint interfaces unchanged and defines only the common
model and bridge objects introduced by this relation.

The left TH-000253 Landau–Zener crossing uses `V` (electronic coupling), `alpha` (sweep
rate of the diabatic energy difference `E₁-E₂`) and `hbar`; the right TH-000235 static
two-level Hamiltonian is given by `a(q)`, `b(q)`, `d(q)`, with adiabatic gap
`ΔE(q)=√((a(q)-d(q))²+4b(q)²)`.

This relation takes the linear-sweep realization `Q=ℝ`, reads `q` as the sweep parameter,
and sets
* `sweepA alpha q = alpha * q / 2`,
* `sweepB V q = V`,
* `sweepD alpha q = -alpha * q / 2`.

Then `a(q)-d(q)=alpha*q`, `b(q)=V`, and the crossing (equal diabatic energies) is `q=0`.
`ChemRelation.crossingGap V alpha` is the right endpoint's adiabatic gap at the crossing;
`ChemRelation.lzExponentOfGap hbar alpha Δ` expresses the left LZ exponent in terms of
the crossing gap; `ChemRelation.funnelHazardOfGap` is the funnel hazard in the same
terms; `ChemRelation.sweepSeam` is the image of the right CI seam in this realization;
`ChemRelation.LinearSweepBridge` explicitly retains the left parameter conditions
`V≠0`, `ħ>0`, `|α|>0`, `ν>0`.

These are only a realization and symbol map inside the declared candidate space. They are
not claims of either theory card and do not assert that general AIE dynamics must be
governed by this linear-sweep realization.
-/

noncomputable section

namespace ChemRelation

/-- 线性扫描实现的第一对角元：`a(q) = alpha*q/2`。
    First diagonal entry of the linear-sweep realization. -/
def sweepA (alpha q : ℝ) : ℝ := alpha * q / 2

/-- 线性扫描实现的第二对角元：`d(q) = -alpha*q/2`。
    Second diagonal entry of the linear-sweep realization. -/
def sweepD (alpha q : ℝ) : ℝ := -(alpha * q / 2)

/-- 线性扫描实现的非对角耦合：`b(q) = V`，其中 `V≠0` 是左端 LZ 耦合。
    Off-diagonal coupling of the linear-sweep realization; `V` is the left LZ coupling. -/
def sweepB (V _q : ℝ) : ℝ := V

/-- 右端绝热能隙在交叉点 `q=0` 的值。
    Right-endpoint adiabatic gap evaluated at the crossing `q=0`. -/
def crossingGap (V alpha : ℝ) : ℝ :=
  CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) 0

/-- 右端 CI 缝在线性扫描实现中的像。
    Image of the right CI seam under the linear-sweep realization. -/
def sweepSeam (V alpha : ℝ) : Set ℝ :=
  CISEAM.seam (sweepA alpha) (sweepB V) (sweepD alpha)

/-- 以交叉点绝热能隙 `Δ` 表示的左端 Landau–Zener 指数：
`π Δ²/(2 ħ |α|)`。
    Left Landau–Zener exponent expressed through the crossing gap `Δ`:
`π Δ²/(2 ħ |α|)`. -/
def lzExponentOfGap (hbar alpha delta0 : ℝ) : ℝ :=
  Real.pi * delta0 ^ 2 / (2 * hbar * |alpha|)

/-- 以交叉点绝热能隙表示的漏斗风险率：`ν (1 - exp(-(π Δ²/(2 ħ |α|))))`。
    Funnel hazard expressed through the crossing gap. -/
def funnelHazardOfGap (nu hbar alpha delta0 : ℝ) : ℝ :=
  nu * (1 - Real.exp (-(lzExponentOfGap hbar alpha delta0)))

/-- 显式保留的左端参数桥前提：`V≠0`、`ħ>0`、`|α|>0`、`ν>0`。
    这些条件来自左端 A1、A3、A4、A5，是 LZ 指数、通过概率和漏斗风险率有定义且为
    正的必要参数条件；右端没有对应的参数。
    Explicit retained left-parameter conditions `V≠0`, `ħ>0`, `|α|>0`, `ν>0`.
    They come from left A1, A3, A4, A5 and are needed for a defined positive LZ exponent
    and hazard; the right endpoint has no counterparts. -/
structure LinearSweepBridge (V hbar alpha nu : ℝ) : Prop where
  hV : V ≠ 0
  hhbar : 0 < hbar
  halpha : |alpha| > 0
  hnu : 0 < nu

end ChemRelation

end
