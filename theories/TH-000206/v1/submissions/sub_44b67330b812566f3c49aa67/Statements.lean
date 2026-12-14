/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — main statements / 主定理与证明.

  【中文】本文件陈述理论卡片的主要结果，证明复用 `Proofs/Speciation.lean`、
  `Proofs/Derivative.lean` 与 `Proofs/Capacity.lean` 中的代数与分析引理。
  * `speciation`：由 `C_a = [HA] + [A⁻]` 与 `K_a = h[A⁻]/[HA]` 唯一解出
    物种分布；
  * `dpH_dh` 与 `dh_dpH`：pH 坐标及其逆的导数；
  * `strongBase_derivative`：电荷平衡函数的导数；
  * `bufferIndex_derivative`：链式法则给出 `β = db/dpH`（主定理）；
  * `bufferIndex_pos`：正参数下 `β > 0`；
  * `acidContribution_max`：酸贡献在 `h = K_a` 取得最大值
    `ln10 · C_a/4`，且当 `h ≠ K_a` 时严格小于该值；
  * `bufferIndex_max_not_at_pKa`：完整 `β` 的最大值不必在 `pK_a`
    （具体正参数见证）。

  未声称的内容：不包含活度系数修正、温度依赖、多质子酸、其他离子对
  电荷平衡的贡献，也不声称完整 `β` 全局最大值的具体位置或存在性。

  【English】This file states the main results of the theory card; the
  proofs reuse the algebraic and analytic lemmas in
  `Proofs/Speciation.lean`, `Proofs/Derivative.lean`, and
  `Proofs/Capacity.lean`.
  * `speciation`: the unique speciation determined by
    `C_a = [HA] + [A⁻]` and `K_a = h[A⁻]/[HA]`;
  * `dpH_dh` and `dh_dpH`: derivatives of the pH coordinate and its
    inverse;
  * `strongBase_derivative`: derivative of the charge-balance function;
  * `bufferIndex_derivative`: the chain rule gives `β = db/dpH`
    (primary theorem);
  * `bufferIndex_pos`: `β > 0` for positive parameters;
  * `acidContribution_max`: the acid contribution has maximum
    `ln10 · C_a/4` at `h = K_a`, and is strictly smaller when `h ≠ K_a`;
  * `bufferIndex_max_not_at_pKa`: the maximum of the full `β` need not be
    at `pK_a` (a concrete positive-parameter witness).

  Not claimed: activity-coefficient corrections, temperature dependence,
  polyprotic acids, other ions in the charge balance, or the location or
  existence of a global maximum of the full `β`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.Speciation
import Proofs.Derivative
import Proofs.Capacity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BUFFER

noncomputable section

/-- 【中文】**物种分布。**
设 `h, K_a > 0`，`HA, A > 0`，并假设质量守恒
`C_a = HA + A` 与平衡关系 `K_a = h A / HA`。则
`A = C_a K_a/(K_a+h)` 且 `HA = C_a h/(K_a+h)`。

[English] **Speciation.**
Let `h, K_a > 0` and `HA, A > 0`, and assume mass conservation
`C_a = HA + A` together with the equilibrium relation
`K_a = h A / HA`. Then `A = C_a K_a/(K_a+h)` and
`HA = C_a h/(K_a+h)`. -/
theorem speciation {Ca Ka h HA A : ℝ}
    (hh : 0 < h) (hKa : 0 < Ka) (hHA : 0 < HA) (hA : 0 < A)
    (hmass : Ca = HA + A) (heq : Ka = h * A / HA) :
    A = anionConc Ca Ka h ∧ HA = acidConc Ca Ka h :=
  speciation_unique_aux hh hKa hHA hA hmass heq

/-- 【中文】pH 关于氢离子浓度的导数：
`dpH/dh = -1/(h ln10)`。

[English] Derivative of pH with respect to hydrogen-ion concentration:
`dpH/dh = -1/(h ln10)`. -/
theorem dpH_dh (h : ℝ) (hh : h ≠ 0) :
    deriv pH h = -1 / (h * logTen) :=
  deriv_pH h hh

/-- 【中文】氢离子浓度关于 pH 的导数：
`dh/dpH = -h ln10`。

[English] Derivative of hydrogen-ion concentration with respect to pH:
`dh/dpH = -h ln10`. -/
theorem dh_dpH (p : ℝ) :
    deriv hOfPH p = -logTen * hOfPH p :=
  deriv_hOfPH p

/-- 【中文】电荷平衡函数关于氢离子浓度的导数：
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`。

[English] Derivative of the charge-balance function with respect to
hydrogen-ion concentration:
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`. -/
theorem strongBase_derivative (Ca Ka Kw h : ℝ)
    (hh : h ≠ 0) (hden : Ka + h ≠ 0) :
    deriv (fun x : ℝ => strongBaseConc Ca Ka Kw x) h =
      -(Ca * Ka / (Ka + h) ^ 2) - Kw / h ^ 2 - 1 :=
  deriv_strongBaseConc Ca Ka Kw h hh hden

/-- 【中文】**缓冲指数作为 `db/dpH`（主定理）。**
设 `C_a, K_a, K_w > 0`，`p` 为任意 pH 值，令 `h = hOfPH p = c° 10^{-p}`。
则
`d/dp b(h(p)) = β(h) = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`。

这是卡片的 `β = db/dpH` 的精确形式：导数在 pH 坐标中取，`h` 由
`hOfPH` 还原。证明使用
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1` 与
`dh/dpH = -h ln10` 的链式法则。

[English] **The buffer index as `db/dpH` (primary theorem).**
Let `C_a, K_a, K_w > 0`, let `p` be any pH value, and set
`h = hOfPH p = c° 10^{-p}`. Then
`d/dp b(h(p)) = β(h) = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`.

This is the exact form of the card's `β = db/dpH`: the derivative is
taken in the pH coordinate and `h` is recovered by `hOfPH`. The proof uses
the chain rule with
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1` and `dh/dpH = -h ln10`. -/
theorem bufferIndex_derivative (Ca Ka Kw : ℝ) (p : ℝ)
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hKw : 0 < Kw) :
    deriv (fun q : ℝ => strongBaseConc Ca Ka Kw (hOfPH q)) p =
      bufferIndex Ca Ka Kw (hOfPH p) :=
  bufferIndex_eq_deriv_aux Ca Ka Kw p hCa hKa hKw

/-- 【中文】**缓冲指数的正性。**
当 `h, C_a, K_a, K_w > 0` 时，`β` 的每一项都为正，故 `β > 0`。

[English] **Positivity of the buffer index.**
When `h, C_a, K_a, K_w > 0`, every term of `β` is positive, hence
`β > 0`. -/
theorem bufferIndex_pos {Ca Ka Kw h : ℝ}
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hKw : 0 < Kw) (hh : 0 < h) :
    0 < bufferIndex Ca Ka Kw h :=
  bufferIndex_pos_aux hCa hKa hKw hh

/-- 【中文】**酸贡献的最大值。**
设 `C_a, K_a > 0`。酸贡献
`ln10 · C_a K_a h/(K_a+h)²` 在 `h = K_a` 处等于 `ln10 · C_a/4`，
并且对任意 `h > 0`、`h ≠ K_a`，它严格小于 `ln10 · C_a/4`。

[English] **Maximum of the acid contribution.**
Let `C_a, K_a > 0`. The acid contribution
`ln10 · C_a K_a h/(K_a+h)²` equals `ln10 · C_a/4` at `h = K_a`, and for
every `h > 0` with `h ≠ K_a` it is strictly smaller than
`ln10 · C_a/4`. -/
theorem acidContribution_max {Ca Ka : ℝ} (hCa : 0 < Ca) (hKa : 0 < Ka) :
    acidContribution Ca Ka Ka = logTen * (Ca / 4) ∧
      ∀ h : ℝ, 0 < h → h ≠ Ka →
        acidContribution Ca Ka h < logTen * (Ca / 4) := by
  constructor
  · exact acidContribution_at_pKa hKa
  · intro h hh hne
    have hden : Ka + h ≠ 0 := by positivity
    have hle := acidContribution_le_quarter_aux (Ca := Ca) (Ka := Ka)
      (h := h) hCa
    have hne' : acidContribution Ca Ka h ≠ logTen * (Ca / 4) := by
      intro heq
      exact hne ((acidContribution_eq_quarter_iff_aux hCa hden).mp heq)
    exact lt_of_le_of_ne hle hne'

/-- 【中文】**完整 `β` 的最大值不必在 `pK_a`。**
存在正参数 `C_a, K_a, K_w` 与 `h ≠ K_a`，使 `β(h) > β(K_a)`。
具体见证：`C_a = 1, K_a = 1, K_w = 1/100, h = 2`。
这是对卡片中水项/强酸强碱项使全局最大值偏移的存在性陈述。

[English] **The maximum of the full `β` need not be at `pK_a`.**
There exist positive parameters `C_a, K_a, K_w` and `h ≠ K_a` with
`β(h) > β(K_a)`. Concrete witness:
`C_a = 1, K_a = 1, K_w = 1/100, h = 2`.
This is the existential statement that the water/strong-acid-strong-base
terms can shift the global maximum away from `pK_a`. -/
theorem bufferIndex_max_not_at_pKa :
    ∃ Ca Ka Kw h : ℝ,
      0 < Ca ∧ 0 < Ka ∧ 0 < Kw ∧ 0 < h ∧ h ≠ Ka ∧
        bufferIndex Ca Ka Kw Ka < bufferIndex Ca Ka Kw h :=
  bufferIndex_max_not_at_pKa_aux

/-- 【中文】在 `h = K_a` 处两种形式的浓度相等，均为 `C_a/2`；这是
物种分布的一个具体检查。

[English] At `h = K_a` the two speciation forms are equal, both `C_a/2`;
this is a concrete check of the speciation. -/
theorem speciation_at_pKa {Ca Ka : ℝ} (hCa : 0 < Ca) (hKa : 0 < Ka) :
    anionConc Ca Ka Ka = Ca / 2 ∧ acidConc Ca Ka Ka = Ca / 2 :=
  speciation_half_at_pKa hCa hKa

end

end BUFFER
