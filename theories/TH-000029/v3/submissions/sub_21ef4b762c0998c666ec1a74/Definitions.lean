/-
  Theory TH-000029 — Goldschmidt Rule (Goldschmidt 规则)
  Definitions module / 定义模块.

  Theory Card (statement_zh): 对 Goldschmidt 容差因子
  t=(r_A+r_O)/(sqrt(2)(r_B+r_O))，设 r_B+r_O>0，则 lo≤t≤hi 等价于
  lo·sqrt(2)(r_B+r_O)−r_O≤r_A≤hi·sqrt(2)(r_B+r_O)−r_O。该结论是所声明
  离子半径模型的代数半径窗口判据，并不保证区间内任何组成都能形成稳定
  钙钛矿；电子结构、容差因子之外的几何因素和温度效应不在陈述范围内。

  Theory Card (statement_en): For the Goldschmidt tolerance factor
  t=(r_A+r_O)/(sqrt(2)(r_B+r_O)) with r_B+r_O>0, the condition lo≤t≤hi is
  equivalent to lo sqrt(2)(r_B+r_O)-r_O≤r_A≤hi sqrt(2)(r_B+r_O)-r_O. This is
  an algebraic radius-window criterion for the declared ionic-radius model.
  It does not assert that any composition inside the interval forms a stable
  perovskite; electronic, tolerance-factor, and temperature effects are
  outside the statement.

  Model fixed in this module / 本模块固定的模型:
  * `toleranceFactor rA rB rO = (rA + rO) / (sqrt 2 * (rB + rO))` — the
    Goldschmidt tolerance factor `t` as a function of the three ionic radii;
  * `idealASiteDistance rB rO = sqrt 2 * (rB + rO)` — the ideal A–O distance
    of the cubic perovskite ABO₃ framework, i.e. the denominator of `t`;
  * `withinTolerance lo hi rA rB rO` — the predicate `lo ≤ t ≤ hi`;
  * `radiusWindow lo hi rB rO` — the exact admissible interval for `rA`,
    `Icc (lo * sqrt 2 * (rB + rO) - rO) (hi * sqrt 2 * (rB + rO) - rO)`.

  Units and conventions / 单位与约定: the three ionic radii `rA`, `rB`, `rO`
  are numerical lengths in one common unit (conventionally ångström, Å); `t`,
  `lo`, `hi`, and `sqrt 2` are dimensionless. The tolerance factor is
  unchanged by a common rescaling of all radii, so the Lean statements are
  unit-independent and use real numbers without unit conversion. The only
  explicit sign hypothesis used by the main result is `0 < rB + rO`, exactly
  as in the card; no positivity of the individual radii is assumed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Defs

namespace Goldschmidt

noncomputable section

/-- Goldschmidt 容差因子（中文）：`t = (r_A + r_O) / (sqrt 2 * (r_B + r_O))`，
其中 `rA`、`rB`、`rO` 分别是 A 位、B 位阳离子与氧离子的半径（同一长度单位）。
分母 `sqrt 2 * (r_B + r_O)` 是立方钙钛矿骨架的理想 A–O 距离。

Goldschmidt tolerance factor: `t = (r_A + r_O) / (sqrt 2 * (r_B + r_O))`,
where `rA`, `rB`, `rO` are the A-site, B-site, and oxygen ionic radii in one
common length unit. The denominator `sqrt 2 * (r_B + r_O)` is the ideal A–O
distance of the cubic perovskite framework. -/
def toleranceFactor (rA rB rO : ℝ) : ℝ :=
  (rA + rO) / (Real.sqrt 2 * (rB + rO))

/-- 理想 A–O 距离（中文）：立方钙钛矿 ABO₃ 骨架中 A 位到氧的理想距离，
`d_AO = sqrt 2 * (r_B + r_O)`，即容差因子的分母。

Ideal A–O distance: in the cubic perovskite ABO₃ framework the ideal A-site
to oxygen distance is `d_AO = sqrt 2 * (r_B + r_O)`, the denominator of the
tolerance factor. -/
def idealASiteDistance (rB rO : ℝ) : ℝ :=
  Real.sqrt 2 * (rB + rO)

/-- 容差区间谓词（中文）：`lo ≤ t ≤ hi`，其中 `t = toleranceFactor rA rB rO`。

Tolerance-interval predicate: `lo ≤ t ≤ hi`, where
`t = toleranceFactor rA rB rO`. -/
def withinTolerance (lo hi rA rB rO : ℝ) : Prop :=
  lo ≤ toleranceFactor rA rB rO ∧ toleranceFactor rA rB rO ≤ hi

/-- A 位半径窗口（中文）：由容差因子区间 `[lo, hi]` 精确导出的 `r_A` 允许区间
`[lo * sqrt 2 * (r_B + r_O) - r_O, hi * sqrt 2 * (r_B + r_O) - r_O]`。

A-site radius window: the exact admissible interval for `r_A` induced by the
tolerance-factor interval `[lo, hi]`,
`[lo * sqrt 2 * (r_B + r_O) - r_O, hi * sqrt 2 * (r_B + r_O) - r_O]`. -/
def radiusWindow (lo hi rB rO : ℝ) : Set ℝ :=
  Set.Icc (lo * Real.sqrt 2 * (rB + rO) - rO)
    (hi * Real.sqrt 2 * (rB + rO) - rO)

/-- 窗口成员判定（中文）：`rA` 属于半径窗口当且仅当显式端点不等式成立。

Window membership: `rA` belongs to the radius window if and only if the
explicit endpoint inequalities hold. -/
theorem mem_radiusWindow {lo hi rA rB rO : ℝ} :
    rA ∈ radiusWindow lo hi rB rO ↔
      lo * Real.sqrt 2 * (rB + rO) - rO ≤ rA ∧
        rA ≤ hi * Real.sqrt 2 * (rB + rO) - rO := by
  rw [radiusWindow, Set.mem_Icc]

end

end Goldschmidt
