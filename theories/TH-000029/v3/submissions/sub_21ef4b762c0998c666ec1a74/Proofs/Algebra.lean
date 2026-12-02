/-
  Theory TH-000029 — Goldschmidt Rule (Goldschmidt 规则)
  Algebraic proof module / 代数证明模块.

  This module proves the real algebra behind the card's radius-window
  criterion. Throughout, `s = rB + rO` is the only quantity constrained,
  and every main result takes the explicit hypothesis `0 < s` exactly as
  the card does:

  * `denominator_pos` — `0 < sqrt 2 * (rB + rO)` when `0 < rB + rO`;
  * `le_toleranceFactor_iff` — `lo ≤ t` iff `lo * sqrt 2 * s - rO ≤ rA`;
  * `toleranceFactor_le_iff` — `t ≤ hi` iff `rA ≤ hi * sqrt 2 * s - rO`;
  * `goldschmidt_rule_algebra` — the two-sided biconditional for
    `withinTolerance`;
  * `toleranceFactor_eq_iff` — the exact preimage of a prescribed tolerance
    value: `t = c` iff `rA = c * sqrt 2 * s - rO`;
  * `toleranceFactor_at_lowerEndpoint` / `toleranceFactor_at_upperEndpoint`
    — the window endpoints are attained and map to `lo` / `hi`;
  * `toleranceFactor_strictMono` — `t` is strictly increasing in `rA`;
  * `radiusWindow_nonempty` — if `lo ≤ hi` and `0 < s`, the window contains
    at least its lower endpoint.

  No physical bridge premise is introduced: these are algebraic identities
  for the declared ionic-radius model. The card's applicability boundaries
  are recorded in `report.json` and are not hypotheses of these lemmas.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Goldschmidt

/-- 中文：`sqrt 2` 是正实数。

`sqrt 2` is a positive real number. -/
theorem sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.2 (by norm_num)

/-- 中文：若 `rB + rO > 0`，则容差因子的分母 `sqrt 2 * (rB + rO)` 为正。

If `rB + rO > 0`, then the denominator `sqrt 2 * (rB + rO)` of the
tolerance factor is positive. -/
theorem denominator_pos {rB rO : ℝ} (h : 0 < rB + rO) :
    0 < Real.sqrt 2 * (rB + rO) :=
  mul_pos sqrt_two_pos h

/-- 中文：设 `rB + rO > 0`。则 `lo ≤ t` 等价于
`lo * sqrt 2 * (rB + rO) - rO ≤ rA`。证明用正分母乘以不等式，再移项。

For `rB + rO > 0`, `lo ≤ t` is equivalent to
`lo * sqrt 2 * (rB + rO) - rO ≤ rA`. The proof multiplies the inequality by
the positive denominator and rearranges. -/
theorem le_toleranceFactor_iff {rA rB rO lo : ℝ} (h : 0 < rB + rO) :
    lo ≤ toleranceFactor rA rB rO ↔
      lo * Real.sqrt 2 * (rB + rO) - rO ≤ rA := by
  have hc : 0 < Real.sqrt 2 * (rB + rO) := denominator_pos h
  rw [toleranceFactor, le_div_iff₀ hc]
  constructor <;> intro h' <;> nlinarith

/-- 中文：设 `rB + rO > 0`。则 `t ≤ hi` 等价于
`rA ≤ hi * sqrt 2 * (rB + rO) - rO`。证明用正分母乘以不等式，再移项。

For `rB + rO > 0`, `t ≤ hi` is equivalent to
`rA ≤ hi * sqrt 2 * (rB + rO) - rO`. The proof multiplies the inequality by
the positive denominator and rearranges. -/
theorem toleranceFactor_le_iff {rA rB rO hi : ℝ} (h : 0 < rB + rO) :
    toleranceFactor rA rB rO ≤ hi ↔
      rA ≤ hi * Real.sqrt 2 * (rB + rO) - rO := by
  have hc : 0 < Real.sqrt 2 * (rB + rO) := denominator_pos h
  rw [toleranceFactor, div_le_iff₀ hc]
  constructor <;> intro h' <;> nlinarith

/-- 中文：设 `rB + rO > 0`。则 `lo ≤ t ≤ hi` 等价于
`lo * sqrt 2 * (rB + rO) - rO ≤ rA` 且
`rA ≤ hi * sqrt 2 * (rB + rO) - rO`。这是卡片半径窗口判据的代数核心。

For `rB + rO > 0`, `lo ≤ t ≤ hi` is equivalent to
`lo * sqrt 2 * (rB + rO) - rO ≤ rA` and
`rA ≤ hi * sqrt 2 * (rB + rO) - rO`. This is the algebraic core of the
card's radius-window criterion. -/
theorem goldschmidt_rule_algebra {lo hi rA rB rO : ℝ} (h : 0 < rB + rO) :
    withinTolerance lo hi rA rB rO ↔
      (lo * Real.sqrt 2 * (rB + rO) - rO ≤ rA ∧
        rA ≤ hi * Real.sqrt 2 * (rB + rO) - rO) := by
  unfold withinTolerance
  rw [le_toleranceFactor_iff h, toleranceFactor_le_iff h]

/-- 中文：设 `rB + rO > 0`。对任意给定容差值 `c`，`t = c` 当且仅当
`rA = c * sqrt 2 * (rB + rO) - rO`。这把容差因子区间逐点拉回到 `r_A`。

For `rB + rO > 0` and any prescribed tolerance value `c`, `t = c` if and only
if `rA = c * sqrt 2 * (rB + rO) - rO`. This pulls the tolerance value back
to the A-site radius pointwise. -/
theorem toleranceFactor_eq_iff {rA rB rO t : ℝ} (h : 0 < rB + rO) :
    toleranceFactor rA rB rO = t ↔
      rA = t * Real.sqrt 2 * (rB + rO) - rO := by
  unfold toleranceFactor
  rw [div_eq_iff (ne_of_gt (denominator_pos h))]
  constructor <;> intro h' <;> nlinarith

/-- 中文：设 `rB + rO > 0`。窗口下端点是可达的，且对应的容差因子恰为 `lo`。

For `rB + rO > 0`, the lower window endpoint is attained and its tolerance
factor is exactly `lo`. -/
theorem toleranceFactor_at_lowerEndpoint {lo rB rO : ℝ} (h : 0 < rB + rO) :
    toleranceFactor (lo * Real.sqrt 2 * (rB + rO) - rO) rB rO = lo := by
  unfold toleranceFactor
  rw [div_eq_iff (ne_of_gt (denominator_pos h))]
  ring

/-- 中文：设 `rB + rO > 0`。窗口上端点是可达的，且对应的容差因子恰为 `hi`。

For `rB + rO > 0`, the upper window endpoint is attained and its tolerance
factor is exactly `hi`. -/
theorem toleranceFactor_at_upperEndpoint {hi rB rO : ℝ} (h : 0 < rB + rO) :
    toleranceFactor (hi * Real.sqrt 2 * (rB + rO) - rO) rB rO = hi := by
  unfold toleranceFactor
  rw [div_eq_iff (ne_of_gt (denominator_pos h))]
  ring

/-- 中文：设 `rB + rO > 0`。容差因子作为 `r_A` 的函数严格递增。

For `rB + rO > 0`, the tolerance factor is strictly increasing as a function
of the A-site radius `r_A`. -/
theorem toleranceFactor_strictMono {rB rO : ℝ} (h : 0 < rB + rO) :
    StrictMono (fun rA : ℝ => toleranceFactor rA rB rO) := by
  intro rA₁ rA₂ hlt
  unfold toleranceFactor
  rw [div_lt_div_iff_of_pos_right (denominator_pos h)]
  linarith

/-- 中文：设 `lo ≤ hi` 且 `rB + rO > 0`。则半径窗口非空（至少含其下端点）。

If `lo ≤ hi` and `rB + rO > 0`, then the radius window is nonempty (it
contains at least its lower endpoint). -/
theorem radiusWindow_nonempty {lo hi rB rO : ℝ} (hlohi : lo ≤ hi)
    (h : 0 < rB + rO) : (radiusWindow lo hi rB rO).Nonempty := by
  refine ⟨lo * Real.sqrt 2 * (rB + rO) - rO, ?_⟩
  rw [mem_radiusWindow]
  constructor
  · linarith
  · have hc : 0 < Real.sqrt 2 * (rB + rO) := denominator_pos h
    have hmul : lo * (Real.sqrt 2 * (rB + rO)) ≤
        hi * (Real.sqrt 2 * (rB + rO)) :=
      mul_le_mul_of_nonneg_right hlohi (le_of_lt hc)
    nlinarith

/-- 中文：容差区间谓词等价于容差因子落在 `Set.Icc lo hi` 中。

The tolerance-interval predicate is equivalent to the tolerance factor
lying in `Set.Icc lo hi`. -/
theorem withinTolerance_iff_mem_Icc {lo hi rA rB rO : ℝ} :
    withinTolerance lo hi rA rB rO ↔ toleranceFactor rA rB rO ∈ Set.Icc lo hi := by
  rw [withinTolerance, Set.mem_Icc]

end Goldschmidt
