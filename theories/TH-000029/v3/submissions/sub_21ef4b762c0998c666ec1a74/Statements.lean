/-
  Theory TH-000029 — Goldschmidt Rule (Goldschmidt 规则)
  Statements module: the results claimed by the Theory Card / 卡片声明结果.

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

  Results / 结果:
  * `goldschmidtRule` — primary result: the exact two-sided equivalence of
    the card, with the explicit hypothesis `0 < rB + rO`;
  * `goldschmidtRule_window` — the same criterion phrased as membership of
    the A-site radius in `radiusWindow`;
  * concrete non-triviality witnesses in `Goldschmidt.Examples`.

  The card's disclaimers (no stability guarantee inside the interval, no
  electronic or temperature effects) are applicability boundaries, not
  hypotheses of the algebraic statements; they are recorded in `report.json`
  (`premise_gaps`, `limitations`) and are not hidden assumptions.
-/
import Proofs

namespace Goldschmidt

/-- 主定理（中文）：对 Goldschmidt 容差因子
`t=(r_A+r_O)/(sqrt 2 (r_B+r_O))`，设 `r_B+r_O>0`，则
`lo ≤ t ≤ hi` 等价于
`lo·sqrt 2 (r_B+r_O) − r_O ≤ r_A ≤ hi·sqrt 2 (r_B+r_O) − r_O`。
这是卡片所声明的精确半径窗口判据；它对任意实数 `lo`、`hi` 与任意实数
离子半径成立，仅以 `r_B+r_O>0` 为显式前提。

Primary theorem: for the Goldschmidt tolerance factor
`t=(r_A+r_O)/(sqrt 2 (r_B+r_O))` with `r_B+r_O>0`, the condition
`lo ≤ t ≤ hi` is equivalent to
`lo·sqrt 2 (r_B+r_O) − r_O ≤ r_A ≤ hi·sqrt 2 (r_B+r_O) − r_O`.
This is the exact radius-window criterion stated by the card; it holds for
arbitrary real `lo`, `hi` and arbitrary real ionic radii, with `r_B+r_O>0`
as the only explicit hypothesis. -/
theorem goldschmidtRule {lo hi rA rB rO : ℝ} (h : 0 < rB + rO) :
    (lo ≤ toleranceFactor rA rB rO ∧ toleranceFactor rA rB rO ≤ hi) ↔
      (lo * Real.sqrt 2 * (rB + rO) - rO ≤ rA ∧
        rA ≤ hi * Real.sqrt 2 * (rB + rO) - rO) := by
  have hiff := goldschmidt_rule_algebra
    (lo := lo) (hi := hi) (rA := rA) (rB := rB) (rO := rO) h
  simpa [withinTolerance] using hiff

/-- 中文：设 `r_B+r_O>0`。容差条件 `lo ≤ t ≤ hi` 等价于 A 位半径落在
半径窗口 `radiusWindow lo hi rB rO` 中；这是 `goldschmidtRule` 的窗口形式，
可直接用于关系分析。

For `r_B+r_O>0`, the tolerance condition `lo ≤ t ≤ hi` is equivalent to the
A-site radius lying in the radius window `radiusWindow lo hi rB rO`. This is
the window form of `goldschmidtRule`, directly usable in relation analysis. -/
theorem goldschmidtRule_window {lo hi rA rB rO : ℝ} (h : 0 < rB + rO) :
    (lo ≤ toleranceFactor rA rB rO ∧ toleranceFactor rA rB rO ≤ hi) ↔
      rA ∈ radiusWindow lo hi rB rO := by
  have hiff := withinTolerance_iff_mem_radiusWindow
    (lo := lo) (hi := hi) (rA := rA) (rB := rB) (rO := rO) h
  simpa [withinTolerance] using hiff

namespace Examples

/-- 中文：`t(3,1,1) = sqrt 2`。取 `r_A=3`、`r_B=1`、`r_O=1`，则
`t = 4/(2 sqrt 2) = sqrt 2`，是一个非平凡的具体求值。

`t(3,1,1) = sqrt 2`. For `r_A=3`, `r_B=1`, `r_O=1`, `t = 4/(2 sqrt 2) =
sqrt 2`, a nontrivial concrete evaluation. -/
theorem example_toleranceFactor_three :
    toleranceFactor 3 1 1 = Real.sqrt 2 := by
  unfold toleranceFactor
  norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
  field_simp
  linarith

/-- 中文：取 `r_B=1`、`r_O=0`、`[lo,hi]=[0,1]`，则 `r_A=1/2` 位于半径窗口
`[0, sqrt 2]` 内，故容差条件成立。这是主定理正向的非空实例。

For `r_B=1`, `r_O=0`, and `[lo,hi]=[0,1]`, the radius `r_A=1/2` lies in the
radius window `[0, sqrt 2]`, so the tolerance condition holds. This is a
nonvacuous forward instance of the primary theorem. -/
theorem example_window_accepts : withinTolerance 0 1 (1 / 2) 1 0 := by
  unfold withinTolerance
  refine (goldschmidtRule (by norm_num : (0 : ℝ) < 1 + 0)).mpr ?_
  constructor
  · norm_num
  · norm_num
    exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)

/-- 中文：取 `r_B=1`、`r_O=1`、`[lo,hi]=[1,2]`，半径窗口为
`[2 sqrt 2 - 1, 4 sqrt 2 - 1]`。`r_A=0` 低于下端点，故容差条件不成立；
这是主定理反向的实质实例。

For `r_B=1`, `r_O=1`, and `[lo,hi]=[1,2]`, the radius window is
`[2 sqrt 2 - 1, 4 sqrt 2 - 1]`. The radius `r_A=0` lies below the lower
endpoint, so the tolerance condition fails: a substantive backward instance
of the primary theorem. -/
theorem example_window_rejects : ¬ withinTolerance 1 2 0 1 1 := by
  intro htol
  unfold withinTolerance at htol
  have h := (goldschmidtRule (lo := 1) (hi := 2) (rA := 0) (rB := 1) (rO := 1)
    (by norm_num : (0 : ℝ) < 1 + 1)).mp htol
  have hlow : 2 * Real.sqrt 2 - 1 ≤ 0 := by
    have := h.1
    nlinarith
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 - 1 := by
    have hsqrt : (1 : ℝ) / 2 < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (by norm_num)
    linarith
  linarith

/-- 中文：取 `lo=1`、`r_B=1`、`r_O=1`，窗口下端点 `r_A = 2 sqrt 2 - 1`
对应的容差因子恰为 `1`，说明端点可达且判据不是空陈述。

With `lo=1`, `r_B=1`, `r_O=1`, the lower window endpoint
`r_A = 2 sqrt 2 - 1` has tolerance factor exactly `1`, so the endpoint is
attained and the criterion is not vacuous. -/
theorem example_endpoint_lower :
    toleranceFactor (1 * Real.sqrt 2 * (1 + 1) - 1) 1 1 = 1 :=
  toleranceFactor_at_lowerEndpoint (by norm_num : (0 : ℝ) < 1 + 1)

/-- 中文：在 `r_B=1`、`r_O=0` 下，`r_A=1/2` 的容差因子严格小于 `r_A=1`
的容差因子，实例化容差因子关于 `r_A` 的严格单调性。

For `r_B=1` and `r_O=0`, the tolerance factor at `r_A=1/2` is strictly
smaller than at `r_A=1`, instantiating strict monotonicity in `r_A`. -/
theorem example_strictMono :
    toleranceFactor (1 / 2) 1 0 < toleranceFactor 1 1 0 :=
  (toleranceFactor_strictMono (rB := 1) (rO := 0)
    (by norm_num : (0 : ℝ) < 1 + 0)) (by norm_num)

/-- 中文：主定理在 `[lo,hi]=[0,1]`、`r_A=1/2`、`r_B=1`、`r_O=0` 上的
实例：左侧容差条件成立，右侧显式端点不等式也成立，且两者由主定理等价。
这给出主定理前提可满足、结论非空的检查。

Instance of the primary theorem at `[lo,hi]=[0,1]`, `r_A=1/2`, `r_B=1`,
`r_O=0`: the tolerance condition on the left holds, the explicit endpoint
inequalities on the right hold, and the two are equivalent by the primary
theorem. This checks that the hypotheses are satisfiable and the conclusion
is nonvacuous. -/
theorem example_primary_instance :
    withinTolerance 0 1 (1 / 2) 1 0 ∧
      ((0 : ℝ) * Real.sqrt 2 * (1 + 0) - 0 ≤ 1 / 2 ∧
        (1 / 2 : ℝ) ≤ 1 * Real.sqrt 2 * (1 + 0) - 0) := by
  have hiff := goldschmidtRule (lo := 0) (hi := 1) (rA := 1 / 2)
    (rB := 1) (rO := 0) (by norm_num : (0 : ℝ) < 1 + 0)
  have hacc : 0 ≤ toleranceFactor (1 / 2) 1 0 ∧
      toleranceFactor (1 / 2) 1 0 ≤ 1 := by
    simpa [withinTolerance] using example_window_accepts
  exact ⟨example_window_accepts, hiff.mp hacc⟩

end Examples

end Goldschmidt
