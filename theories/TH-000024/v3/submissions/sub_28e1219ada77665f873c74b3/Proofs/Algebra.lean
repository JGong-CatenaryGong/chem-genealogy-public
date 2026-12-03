/-
  Theory TH-000024 — Bell–Evans–Polanyi Relation (Bell–Evans–Polanyi 关系)
  Algebraic proof module.

  This module proves the real algebra of the symmetric interval comparison fixed in
  `Definitions.lean`:

  * `bepDefect_eq` — the exact signed deviation `E_a(x) − L(x) = x²/(4λ)`;
  * `bepDeviation_eq` — for `λ > 0` the absolute deviation is `x²/(4λ)`;
  * `bepDeviation_eq_zero_iff` — the line touches the barrier only at `x = 0`;
  * `bepDeviation_symmetric` — the deviation is even in the reaction-energy coordinate;
  * `windowConforms_iff_maxDeviation_le` — the pointwise bound on `[-w, w]` is
    equivalent to the endpoint bound `w²/(4λ) ≤ tol`;
  * `maxDeviation_le_iff_radius` — the endpoint bound is equivalent to
    `w ≤ 2 sqrt(λ·tol)` for `w ≥ 0` and `tol > 0`;
  * `windowConforms_iff_radius` — the combined exact interval criterion;
  * `windowConforms_at_radius` — the radius is attained, so the criterion is sharp;
  * `windowConforms_mono` — shrinking the window preserves conformance.

  Every statement is a theorem about real numbers with explicit hypotheses
  `0 < λ`, `w ≥ 0`, `tol > 0` where needed; no condition is hidden in a structure or
  typeclass. No physical premise and no custom axiomatic declaration is introduced.
  The card's scope boundaries are recorded in `report.json`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only the modules listed below are imported; the umbrella `Mathlib` module is
  deliberately avoided.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace BEP

/-! ## The exact deviation identity -/

/-- 有符号偏差恒等式（中文）：当 `λ ≠ 0` 时，
`E_a(x) − L(x) = x²/(4λ)`。BEP 直线在热中性点与抛物线相切，偏差恰为二次项。

Signed deviation identity: for `λ ≠ 0`,
`E_a(x) - L(x) = x²/(4λ)`. The BEP line is tangent to the parabola at
thermoneutrality and the deviation is exactly the quadratic term. -/
theorem bepDefect_eq {lam x : ℝ} (hlam : lam ≠ 0) :
    bepDefect lam x = x ^ 2 / (4 * lam) := by
  unfold bepDefect bepLine activationEnergy
  field_simp
  ring

/-- 绝对偏差恒等式（中文）：当 `λ > 0` 时，
`|E_a(x) − L(x)| = x²/(4λ)`。右端非负，故绝对值可以去掉。

Absolute deviation identity: for `λ > 0`,
`|E_a(x) - L(x)| = x²/(4λ)`. The right-hand side is nonnegative, so the
absolute value can be dropped. -/
theorem bepDeviation_eq {lam x : ℝ} (hlam : 0 < lam) :
    bepDeviation lam x = x ^ 2 / (4 * lam) := by
  rw [bepDeviation, bepDefect_eq (ne_of_gt hlam),
    abs_of_nonneg (div_nonneg (sq_nonneg x) (by positivity))]

/-- 绝对偏差非负（中文）：对一切 `λ`、`x`，`0 ≤ |E_a(x) − L(x)|`。

The absolute deviation is nonnegative for every `λ` and `x`. -/
theorem bepDeviation_nonneg (lam x : ℝ) : 0 ≤ bepDeviation lam x :=
  abs_nonneg _

/-- 零反应能处的偏差为零（中文）：当 `λ > 0` 时，
`|E_a(0) − L(0)| = 0`，即 BEP 直线在热中性点与抛物线相切。

At zero reaction energy the deviation vanishes: for `λ > 0`,
`|E_a(0) - L(0)| = 0`, i.e. the BEP line is tangent to the parabola at
thermoneutrality. -/
theorem bepDeviation_at_zero {lam : ℝ} (hlam : 0 < lam) :
    bepDeviation lam 0 = 0 := by
  rw [bepDeviation_eq hlam]
  norm_num

/-- 偏差为零的判据（中文）：当 `λ > 0` 时，`|E_a(x) − L(x)| = 0 ↔ x = 0`。
BEP 直线只在热中性点与抛物线重合。

Vanishing criterion: for `λ > 0`, `|E_a(x) - L(x)| = 0 ↔ x = 0`. The BEP
line coincides with the parabola only at thermoneutrality. -/
theorem bepDeviation_eq_zero_iff {lam x : ℝ} (hlam : 0 < lam) :
    bepDeviation lam x = 0 ↔ x = 0 := by
  rw [bepDeviation_eq hlam, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h
    · exact absurd h (by positivity)
  · rintro rfl
    norm_num

/-- 偏差关于反应能坐标是偶函数（中文）：当 `λ > 0` 时，
`|E_a(−x) − L(−x)| = |E_a(x) − L(x)|`。因此对称区间 `[−w, w]` 上的偏差由 `|x|`
决定。

The deviation is even in the reaction-energy coordinate: for `λ > 0`,
`|E_a(-x) - L(-x)| = |E_a(x) - L(x)|`. Hence on the symmetric interval
`[-w, w]` the deviation is governed by `|x|`. -/
theorem bepDeviation_symmetric {lam x : ℝ} (hlam : 0 < lam) :
    bepDeviation lam (-x) = bepDeviation lam x := by
  rw [bepDeviation_eq hlam, bepDeviation_eq hlam]
  ring

/-! ## The window bound and its exact interval condition -/

/-- 窗口端点取到最大偏差（中文）：当 `λ > 0` 且 `x ∈ [−w, w]` 时，
`|E_a(x) − L(x)| ≤ w²/(4λ)`，且在端点 `x = ±w` 取等。

The window endpoint attains the maximal deviation: for `λ > 0` and
`x ∈ [-w, w]`, `|E_a(x) - L(x)| ≤ w²/(4λ)`, with equality at `x = ±w`. -/
theorem bepDeviation_le_of_mem {lam w x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Icc (-w) w) :
    bepDeviation lam x ≤ w ^ 2 / (4 * lam) := by
  have hxabs : |x| ≤ w := abs_le.mpr hx
  have hxsq : x ^ 2 ≤ w ^ 2 := by
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ w ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxabs 2
  have h4 : (0 : ℝ) < 4 * lam := by linarith
  rw [bepDeviation_eq hlam]
  exact div_le_div_of_nonneg_right hxsq (le_of_lt h4)

/-- 窗口条件与端点界等价（中文）：当 `λ > 0`、`w ≥ 0` 时，
`|E_a(x) − L(x)| ≤ tol` 在整条区间 `[−w, w]` 上成立，当且仅当端点界
`w²/(4λ) ≤ tol` 成立。正向在端点 `x = w` 处检验，反向使用 `x² ≤ w²`。

Window condition equals the endpoint bound: for `λ > 0` and `w ≥ 0`, the
deviation is at most `tol` on the whole interval `[-w, w]` if and only if the
endpoint bound `w²/(4λ) ≤ tol` holds. The forward direction is tested at the
endpoint `x = w`; the backward direction uses `x² ≤ w²`. -/
theorem windowConforms_iff_maxDeviation_le {lam tol w : ℝ} (hlam : 0 < lam)
    (hw : 0 ≤ w) :
    WindowConforms lam tol w ↔ w ^ 2 / (4 * lam) ≤ tol := by
  constructor
  · intro h
    have hwmem : w ∈ Set.Icc (-w) w := ⟨by linarith, le_rfl⟩
    have h1 := h w hwmem
    rwa [bepDeviation_eq hlam] at h1
  · intro h x hx
    exact le_trans (bepDeviation_le_of_mem hlam hx) h

/-- 端点界与容差半径等价（中文）：当 `λ > 0`、`tol > 0`、`w ≥ 0` 时，
`w²/(4λ) ≤ tol ↔ w ≤ 2 sqrt(λ·tol)`。证明用 `Real.le_sqrt` 消去平方根，
并用 `sqrt(4·(λ·tol)) = 2 sqrt(λ·tol)`。

Endpoint bound equals the tolerance radius: for `λ > 0`, `tol > 0` and
`w ≥ 0`, `w²/(4λ) ≤ tol ↔ w ≤ 2 sqrt(λ·tol)`. The proof eliminates the square
root with `Real.le_sqrt` and uses `sqrt(4·(λ·tol)) = 2 sqrt(λ·tol)`. -/
theorem maxDeviation_le_iff_radius {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) :
    w ^ 2 / (4 * lam) ≤ tol ↔ w ≤ 2 * Real.sqrt (lam * tol) := by
  have h4 : (0 : ℝ) < 4 * lam := by linarith
  have h4nonneg : 0 ≤ 4 * (lam * tol) := by positivity
  have hsqrt4' : Real.sqrt (4 : ℝ) = 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num)
    nlinarith [Real.sqrt_nonneg (4 : ℝ)]
  have hsqrt4 : Real.sqrt (4 * (lam * tol)) = 2 * Real.sqrt (lam * tol) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4']
  rw [div_le_iff₀ h4, ← hsqrt4, Real.le_sqrt hw h4nonneg]
  ring_nf

/-- 精确区间判据（中文）：当 `λ > 0`、`tol > 0`、`w ≥ 0` 时，
`|E_a(x) − L(x)| ≤ tol` 在整个 `[−w, w]` 上成立，当且仅当
`w ≤ 2 sqrt(λ·tol)`。这是卡片主陈述的 `WindowConforms` 形式。

Exact interval criterion: for `λ > 0`, `tol > 0` and `w ≥ 0`, the deviation
`|E_a(x) - L(x)|` is at most `tol` on the whole interval `[-w, w]` if and only
if `w ≤ 2 sqrt(λ·tol)`. This is the `WindowConforms` form of the card's main
statement. -/
theorem windowConforms_iff_radius {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) :
    WindowConforms lam tol w ↔ w ≤ bepRadius lam tol := by
  rw [windowConforms_iff_maxDeviation_le hlam hw]
  exact maxDeviation_le_iff_radius hlam htol hw

/-- 容差半径非负（中文）：当 `λ > 0`、`tol > 0` 时，`0 ≤ 2 sqrt(λ·tol)`。

The tolerance radius is nonnegative: for `λ > 0` and `tol > 0`,
`0 ≤ 2 sqrt(λ·tol)`. -/
theorem bepRadius_nonneg {lam tol : ℝ} (hlam : 0 < lam) (htol : 0 < tol) :
    0 ≤ bepRadius lam tol := by
  unfold bepRadius
  positivity

/-- 容差半径为正（中文）：当 `λ > 0`、`tol > 0` 时，`0 < 2 sqrt(λ·tol)`。

The tolerance radius is positive: for `λ > 0` and `tol > 0`,
`0 < 2 sqrt(λ·tol)`. -/
theorem bepRadius_pos {lam tol : ℝ} (hlam : 0 < lam) (htol : 0 < tol) :
    0 < bepRadius lam tol := by
  unfold bepRadius
  positivity

/-- 半径可取到（中文）：当 `λ > 0`、`tol > 0` 时，取 `w = 2 sqrt(λ·tol)` 的整个
区间 `[−w, w]` 仍满足容差。因此主判据是精确的，而不是保守估计。

The radius is attained: for `λ > 0` and `tol > 0`, the whole interval
`[-w, w]` with `w = 2 sqrt(λ·tol)` still conforms. The criterion is therefore
exact, not conservative. -/
theorem windowConforms_at_radius {lam tol : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) :
    WindowConforms lam tol (bepRadius lam tol) :=
  (windowConforms_iff_radius hlam htol (bepRadius_nonneg hlam htol)).mpr le_rfl

/-- 窗口单调性（中文）：若 `w₁ ≤ w₂` 且容差在 `[−w₂, w₂]` 上成立，则它在更小的
区间 `[−w₁, w₁]` 上也成立。

Window monotonicity: if `w₁ ≤ w₂` and the tolerance holds on `[-w₂, w₂]`,
then it holds on the smaller interval `[-w₁, w₁]`. -/
theorem windowConforms_mono {lam tol w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (h : WindowConforms lam tol w₂) : WindowConforms lam tol w₁ := by
  intro x hx
  exact h x ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- 半径的充分方向（中文）：当 `λ > 0`、`tol > 0`、`w ≥ 0` 且
`w ≤ 2 sqrt(λ·tol)` 时，偏差在 `[−w, w]` 上不超过 `tol`。

Sufficiency direction of the radius: for `λ > 0`, `tol > 0`, `w ≥ 0` and
`w ≤ 2 sqrt(λ·tol)`, the deviation is at most `tol` on `[-w, w]`. -/
theorem windowConforms_of_le_radius {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) (h : w ≤ bepRadius lam tol) :
    WindowConforms lam tol w :=
  (windowConforms_iff_radius hlam htol hw).mpr h

/-- 半径的必要方向（中文）：当 `λ > 0`、`tol > 0`、`w ≥ 0` 且偏差在 `[−w, w]`
上不超过 `tol` 时，必有 `w ≤ 2 sqrt(λ·tol)`。

Necessity direction of the radius: for `λ > 0`, `tol > 0`, `w ≥ 0`, if the
deviation is at most `tol` on `[-w, w]`, then `w ≤ 2 sqrt(λ·tol)`. -/
theorem le_radius_of_windowConforms {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) (h : WindowConforms lam tol w) :
    w ≤ bepRadius lam tol :=
  (windowConforms_iff_radius hlam htol hw).mp h

end BEP
