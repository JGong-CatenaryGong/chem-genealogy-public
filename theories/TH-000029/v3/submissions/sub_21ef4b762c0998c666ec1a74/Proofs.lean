/-
  Theory TH-000029 — Goldschmidt Rule (Goldschmidt 规则)
  Card-level proof module / 卡片级证明模块.

  This module combines the definitions with the real algebra of
  `Proofs/Algebra.lean`:

  * `withinTolerance_iff_mem_radiusWindow` — `lo ≤ t ≤ hi` iff `rA` lies in
    the radius window;
  * `radiusWindow_eq_preimage` — the radius window is exactly the preimage of
    `Set.Icc lo hi` under `toleranceFactor`;
  * `radiusWindow_mono` — shrinking the tolerance interval shrinks the
    radius window, with endpoint-wise monotonicity.

  These are card-level interface results. They make the window definition
  usable in relation analysis without unfolding it, and they are the
  statements consumed by `Statements.lean`.
-/
import Proofs.Algebra

namespace Goldschmidt

/-- 中文：设 `rB + rO > 0`。容差条件 `lo ≤ t ≤ hi` 等价于 A 位半径
`rA` 落在半径窗口 `radiusWindow lo hi rB rO` 内。

For `rB + rO > 0`, the tolerance condition `lo ≤ t ≤ hi` is equivalent to
the A-site radius `rA` lying in the radius window
`radiusWindow lo hi rB rO`. -/
theorem withinTolerance_iff_mem_radiusWindow {lo hi rA rB rO : ℝ}
    (h : 0 < rB + rO) :
    withinTolerance lo hi rA rB rO ↔ rA ∈ radiusWindow lo hi rB rO := by
  rw [mem_radiusWindow, ← goldschmidt_rule_algebra h]

/-- 中文：设 `rB + rO > 0`。半径窗口恰是容差因子在区间 `[lo, hi]` 下的原像：
`radiusWindow lo hi rB rO = {rA | t(rA, rB, rO) ∈ Set.Icc lo hi}`。

For `rB + rO > 0`, the radius window is exactly the preimage of the interval
`[lo, hi]` under the tolerance factor:
`radiusWindow lo hi rB rO = {rA | t(rA, rB, rO) ∈ Set.Icc lo hi}`. -/
theorem radiusWindow_eq_preimage {lo hi rB rO : ℝ} (h : 0 < rB + rO) :
    radiusWindow lo hi rB rO =
      {rA : ℝ | toleranceFactor rA rB rO ∈ Set.Icc lo hi} := by
  ext rA
  change rA ∈ radiusWindow lo hi rB rO ↔ toleranceFactor rA rB rO ∈ Set.Icc lo hi
  rw [← withinTolerance_iff_mem_radiusWindow h, ← withinTolerance_iff_mem_Icc]

/-- 中文：设 `rB + rO > 0` 且 `lo' ≤ lo`、`hi ≤ hi'`。则容差区间
`[lo, hi]` 的半径窗口包含于容差区间 `[lo', hi']` 的半径窗口。特别地，
更大的容差因子区间给出更大的 A 位半径允许区间。

For `rB + rO > 0` with `lo' ≤ lo` and `hi ≤ hi'`, the radius window of
`[lo, hi]` is contained in the radius window of `[lo', hi']`. In particular,
a larger tolerance-factor interval gives a larger admissible A-site radius
interval. -/
theorem radiusWindow_mono {lo hi lo' hi' rB rO : ℝ} (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') (h : 0 < rB + rO) :
    radiusWindow lo hi rB rO ⊆ radiusWindow lo' hi' rB rO := by
  intro rA hr
  rw [mem_radiusWindow] at hr ⊢
  have hc : 0 < Real.sqrt 2 * (rB + rO) := denominator_pos h
  constructor
  · have hmul : lo' * (Real.sqrt 2 * (rB + rO)) ≤
        lo * (Real.sqrt 2 * (rB + rO)) :=
      mul_le_mul_of_nonneg_right hlo (le_of_lt hc)
    linarith
  · have hmul : hi * (Real.sqrt 2 * (rB + rO)) ≤
        hi' * (Real.sqrt 2 * (rB + rO)) :=
      mul_le_mul_of_nonneg_right hhi (le_of_lt hc)
    linarith

end Goldschmidt
