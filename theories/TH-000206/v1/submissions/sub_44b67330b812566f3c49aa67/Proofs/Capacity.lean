/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — capacity estimates / 缓冲容量估计模块.

  【中文】本模块证明缓冲指数的正性与酸贡献的最大值：
  * 当 `h, C_a, K_a, K_w > 0` 时，`β` 的酸项、水项及总和都严格为正；
  * 酸项 `C_a K_a h/(K_a+h)²` 不超过 `C_a/4`，等号当且仅当 `h = K_a`；
  * 因此酸贡献 `ln10 · C_a K_a h/(K_a+h)²` 的最大值为
    `ln10 · C_a/4`，在 `h = K_a` 处取得；
  * 一个具体反例表明完整 `β` 的最大值不必在 `pK_a`：取
    `C_a = 1, K_a = 1, K_w = 10⁻¹⁴`，在 `h = 2 ≠ K_a` 处的 `β`
    大于在 `h = K_a = 1` 处的 `β`。

  这些结论只使用实数不等式与代数恒等式，不涉及数值优化算法。

  【English】This module proves positivity of the buffer index and the
  maximum of its acid contribution:
  * when `h, C_a, K_a, K_w > 0`, the acid term, water term, and their sum
    are all strictly positive;
  * the acid term `C_a K_a h/(K_a+h)²` is at most `C_a/4`, with equality
    iff `h = K_a`;
  * hence the acid contribution `ln10 · C_a K_a h/(K_a+h)²` has maximum
    `ln10 · C_a/4`, attained at `h = K_a`;
  * a concrete counterexample shows that the maximum of the full `β`
    need not be at `pK_a`: with `C_a = 1, K_a = 1, K_w = 10⁻¹⁴`, the
    value of `β` at `h = 2 ≠ K_a` is larger than at `h = K_a = 1`.

  These results use only real inequalities and algebraic identities, not a
  numerical optimisation algorithm.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BUFFER

noncomputable section

/-- 【中文】在正参数下酸项严格为正：
`0 < C_a K_a h/(K_a+h)²`。

[English] The acid term is strictly positive under positive parameters:
`0 < C_a K_a h/(K_a+h)²`. -/
theorem acidTerm_pos {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hh : 0 < h) :
    0 < acidTerm Ca Ka h := by
  unfold acidTerm
  have hden : 0 < Ka + h := by linarith
  have hsq : 0 < (Ka + h) ^ 2 := sq_pos_of_pos hden
  exact div_pos (by positivity) hsq

/-- 【中文】在正参数下水/强酸强碱项严格为正：
`0 < h + K_w/h`。

[English] The water/strong-acid-strong-base term is strictly positive
under positive parameters: `0 < h + K_w/h`. -/
theorem waterTerm_pos {Kw h : ℝ} (hKw : 0 < Kw) (hh : 0 < h) :
    0 < waterTerm Kw h := by
  unfold waterTerm
  have hdiv : 0 < Kw / h := div_pos hKw hh
  linarith

/-- 【中文】酸贡献 `ln10 · C_a K_a h/(K_a+h)²` 严格为正。

[English] The acid contribution `ln10 · C_a K_a h/(K_a+h)²` is strictly
positive. -/
theorem acidContribution_pos {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hh : 0 < h) :
    0 < acidContribution Ca Ka h := by
  unfold acidContribution
  exact mul_pos logTen_pos (acidTerm_pos hCa hKa hh)

/-- 【中文】水/强酸强碱贡献 `ln10 · (h + K_w/h)` 严格为正。

[English] The water/strong-acid-strong-base contribution
`ln10 · (h + K_w/h)` is strictly positive. -/
theorem waterContribution_pos {Kw h : ℝ} (hKw : 0 < Kw) (hh : 0 < h) :
    0 < waterContribution Kw h := by
  unfold waterContribution
  exact mul_pos logTen_pos (waterTerm_pos hKw hh)

/-- 【中文】**缓冲指数的正性。**
当 `h, C_a, K_a, K_w > 0` 时，`β = ln10 (酸项 + 水项)` 严格为正。

[English] **Positivity of the buffer index.**
When `h, C_a, K_a, K_w > 0`, `β = ln10 (acid term + water term)` is
strictly positive. -/
theorem bufferIndex_pos_aux {Ca Ka Kw h : ℝ}
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hKw : 0 < Kw) (hh : 0 < h) :
    0 < bufferIndex Ca Ka Kw h := by
  rw [bufferIndex_eq_contributions]
  exact add_pos (acidContribution_pos hCa hKa hh)
    (waterContribution_pos hKw hh)

/-- 【中文】酸项的上界：
`C_a K_a h/(K_a+h)² ≤ C_a/4`。等价于 `4 K_a h ≤ (K_a+h)²`，即
`0 ≤ (K_a-h)²`。

[English] Upper bound for the acid term:
`C_a K_a h/(K_a+h)² ≤ C_a/4`. This is equivalent to
`4 K_a h ≤ (K_a+h)²`, i.e. `0 ≤ (K_a-h)²`. -/
theorem acidTerm_le_quarter {Ca Ka h : ℝ} (hCa : 0 < Ca) :
    acidTerm Ca Ka h ≤ Ca / 4 := by
  unfold acidTerm
  by_cases hden : Ka + h = 0
  · rw [hden]
    norm_num
    positivity
  · have hsq : 0 < (Ka + h) ^ 2 := sq_pos_of_ne_zero hden
    rw [div_le_iff₀ hsq]
    nlinarith [sq_nonneg (Ka - h), hCa]

/-- 【中文】酸项取到上界 `C_a/4` 当且仅当 `h = K_a`（在 `C_a > 0`、
`K_a + h ≠ 0` 下）。

[English] The acid term attains the upper bound `C_a/4` iff `h = K_a`
(under `C_a > 0` and `K_a + h ≠ 0`). -/
theorem acidTerm_eq_quarter_iff {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hden : Ka + h ≠ 0) :
    acidTerm Ca Ka h = Ca / 4 ↔ h = Ka := by
  unfold acidTerm
  have hsq : 0 < (Ka + h) ^ 2 := sq_pos_of_ne_zero hden
  constructor
  · intro heq
    have hEq : Ca * Ka * h = (Ca / 4) * (Ka + h) ^ 2 := by
      field_simp [hden] at heq ⊢
      linarith [heq]
    have h4 : 4 * (Ca * Ka * h) = Ca * (Ka + h) ^ 2 := by
      linarith [hEq]
    have hsquare : (Ka - h) ^ 2 = 0 := by
      nlinarith [h4, hCa]
    have hzero : Ka - h = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · intro hh
    subst hh
    have hvar : h ≠ 0 := by
      intro hzero
      apply hden
      linarith
    field_simp [hden, hvar]
    ring

/-- 【中文】当 `h ≠ K_a` 时酸项严格小于 `C_a/4`。

[English] When `h ≠ K_a`, the acid term is strictly below `C_a/4`. -/
theorem acidTerm_lt_quarter_of_ne {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hden : Ka + h ≠ 0) (hne : h ≠ Ka) :
    acidTerm Ca Ka h < Ca / 4 := by
  have hle := acidTerm_le_quarter (Ca := Ca) (Ka := Ka) (h := h) hCa
  have hne' : acidTerm Ca Ka h ≠ Ca / 4 := by
    intro heq
    exact hne ((acidTerm_eq_quarter_iff hCa hden).mp heq)
  exact lt_of_le_of_ne hle hne'

/-- 【中文】酸贡献的上界：
`ln10 · C_a K_a h/(K_a+h)² ≤ ln10 · C_a/4`。

[English] Upper bound for the acid contribution:
`ln10 · C_a K_a h/(K_a+h)² ≤ ln10 · C_a/4`. -/
theorem acidContribution_le_quarter_aux {Ca Ka h : ℝ} (hCa : 0 < Ca) :
    acidContribution Ca Ka h ≤ logTen * (Ca / 4) := by
  unfold acidContribution
  exact mul_le_mul_of_nonneg_left
    (acidTerm_le_quarter (Ca := Ca) (Ka := Ka) (h := h) hCa)
    (le_of_lt logTen_pos)

/-- 【中文】酸贡献达到最大值 `ln10 · C_a/4` 当且仅当 `h = K_a`。

[English] The acid contribution attains its maximum `ln10 · C_a/4` iff
`h = K_a`. -/
theorem acidContribution_eq_quarter_iff_aux {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hden : Ka + h ≠ 0) :
    acidContribution Ca Ka h = logTen * (Ca / 4) ↔ h = Ka := by
  unfold acidContribution
  constructor
  · intro heq
    have hterm : acidTerm Ca Ka h = Ca / 4 :=
      mul_left_cancel₀ logTen_ne_zero heq
    exact (acidTerm_eq_quarter_iff hCa hden).mp hterm
  · intro hh
    subst hh
    congr 1
    exact (acidTerm_eq_quarter_iff hCa hden).mpr rfl

/-- 【中文】在 `h = K_a` 处，酸项恰好为 `C_a/4`，因此缓冲指数的酸贡献
为 `ln10 · C_a/4`。

[English] At `h = K_a`, the acid term is exactly `C_a/4`; hence the acid
contribution to the buffer index is `ln10 · C_a/4`. -/
theorem acidContribution_at_pKa {Ca Ka : ℝ} (hKa : 0 < Ka) :
    acidContribution Ca Ka Ka = logTen * (Ca / 4) := by
  unfold acidContribution acidTerm
  have hKa_ne : Ka ≠ 0 := ne_of_gt hKa
  field_simp [hKa_ne]
  ring

/-- 【中文】在 `h = K_a` 处缓冲指数的显式值：
`β = ln10 (C_a/4 + K_a + K_w/K_a)`。

[English] Explicit value of the buffer index at `h = K_a`:
`β = ln10 (C_a/4 + K_a + K_w/K_a)`. -/
theorem bufferIndex_at_pKa (Ca Ka Kw : ℝ) (hKa : 0 < Ka) :
    bufferIndex Ca Ka Kw Ka = logTen * (Ca / 4 + Ka + Kw / Ka) := by
  unfold bufferIndex acidTerm waterTerm
  have hKa_ne : Ka ≠ 0 := ne_of_gt hKa
  field_simp [hKa_ne]
  ring

/-- 【中文】**完整缓冲指数的最大值不必在 `pK_a`。**
存在正参数 `C_a, K_a, K_w` 与 `h ≠ K_a`，使得
`β(h) > β(K_a)`。具体取 `C_a = 1, K_a = 1, K_w = 10⁻¹⁴, h = 2`。

这是对卡片“完整 β 还含强酸和强碱区域的水项，故其全局最大值不必位于
pK_a”的存在性形式化；它不声称全局最大值的位置或不存在性。

[English] **The maximum of the full buffer index need not be at `pK_a`.**
There exist positive parameters `C_a, K_a, K_w` and `h ≠ K_a` such that
`β(h) > β(K_a)`. Concretely, take `C_a = 1, K_a = 1, K_w = 10⁻¹⁴,
h = 2`.

This formalises the card's statement that the full `β` also contains the
strong-acid and strong-base water terms, so its global maximum need not be
at `pK_a`; it does not claim the location or nonexistence of a global
maximum. -/
theorem bufferIndex_max_not_at_pKa_aux :
    ∃ Ca Ka Kw h : ℝ,
      0 < Ca ∧ 0 < Ka ∧ 0 < Kw ∧ 0 < h ∧ h ≠ Ka ∧
        bufferIndex Ca Ka Kw Ka < bufferIndex Ca Ka Kw h := by
  refine ⟨1, 1, (1 : ℝ) / 100000000000000, 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  unfold bufferIndex acidTerm waterTerm logTen
  norm_num
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)]

end

end BUFFER
