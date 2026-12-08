/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Proofs module.

  Technical algebraic lemmas used by `Statements.lean`.  All of them are
  rearrangements of the single identity `g1 * B12 = g2 * B21` and of the card's
  definition `(g2 / g1) * B21`; none of them introduces a physical assumption
  beyond the explicit non-vanishing of the denominators that occur in the
  displayed formula.

  * `detailedBalance_comm` — the relation is symmetric under swapping the two
    levels (including their coefficients).
  * `detailedBalance_iff_ratio` — `B12 / B21 = g2 / g1` (ratio form).
  * `detailedBalance_iff_perSublevel_eq` — `B12 / g2 = B21 / g1` (intrinsic
    per-sublevel coefficient form).
  * `detailedBalance_iff_exists_reduced` — both coefficients are determined by
    one reduced coefficient `k`: `B12 = k / g1` and `B21 = k / g2`.
  * `detailedBalance_scale` — the relation is invariant under a common rescaling
    of the two B coefficients (so the card's identity alone fixes only their
    ratio, not their absolute magnitude).
  * `absorptionCoefficient_eq_of_detailedBalance` and
    `detailedBalance_of_absorptionCoefficient_eq` — the two directions of the
    card's biconditional.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，证明模块。

  `Statements.lean` 使用的技术性代数引理。它们全部是恒等式
  `g1 * B12 = g2 * B21` 与卡片定义 `(g2 / g1) * B21` 的代数改写；除了显示公式中
  分母的显式非零条件外，不引入任何物理假设。

  * `detailedBalance_comm` —— 交换两个能级（连同其系数）后关系对称。
  * `detailedBalance_iff_ratio` —— `B12 / B21 = g2 / g1`（比值形式）。
  * `detailedBalance_iff_perSublevel_eq` —— `B12 / g2 = B21 / g1`（内禀逐子能级
    系数形式）。
  * `detailedBalance_iff_exists_reduced` —— 两个系数由单个约化系数 `k` 决定：
    `B12 = k / g1` 且 `B21 = k / g2`。
  * `detailedBalance_scale` —— 关系在两个 B 系数共同缩放时不变（故卡片恒等式
    只固定其比值，而不固定绝对大小）。
  * `absorptionCoefficient_eq_of_detailedBalance` 与
    `detailedBalance_of_absorptionCoefficient_eq` —— 卡片双条件句的两个方向。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Einstein

/-! ## The biconditional, direction by direction -/

/-- If `g1 * B12 = g2 * B21` and `g1 ≠ 0`, then the card's absorption
    coefficient `(g2 / g1) * B21` equals `B12`.

    若 `g1 * B12 = g2 * B21` 且 `g1 ≠ 0`，则卡片吸收系数
    `(g2 / g1) * B21` 等于 `B12`。 -/
theorem absorptionCoefficient_eq_of_detailedBalance {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (h : detailedBalance g1 g2 B12 B21) :
    absorptionCoefficient g1 g2 B21 = B12 := by
  unfold detailedBalance at h
  unfold absorptionCoefficient
  rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ B12 hg1]

/-- If the card's absorption coefficient `(g2 / g1) * B21` equals `B12` and
    `g1 ≠ 0`, then `g1 * B12 = g2 * B21`.

    若卡片吸收系数 `(g2 / g1) * B21` 等于 `B12` 且 `g1 ≠ 0`，则
    `g1 * B12 = g2 * B21`。 -/
theorem detailedBalance_of_absorptionCoefficient_eq {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (h : absorptionCoefficient g1 g2 B21 = B12) :
    detailedBalance g1 g2 B12 B21 := by
  unfold absorptionCoefficient at h
  unfold detailedBalance
  rw [← h]
  field_simp

/-! ## Equivalent rearrangements of detailed balance -/

/-- Detailed balance is symmetric under swapping the two levels together with
    their coefficients: `g1 * B12 = g2 * B21` iff `g2 * B21 = g1 * B12`.

    细平衡在同时交换两个能级及其系数时对称：
    `g1 * B12 = g2 * B21` 当且仅当 `g2 * B21 = g1 * B12`。 -/
theorem detailedBalance_comm (g1 g2 B12 B21 : ℝ) :
    detailedBalance g1 g2 B12 B21 ↔ g2 * B21 = g1 * B12 := by
  unfold detailedBalance
  exact eq_comm

/-- Ratio form of the card's relation: for nonzero `B21` and `g1`, detailed
    balance is equivalent to `B12 / B21 = g2 / g1`.

    卡片关系的比值形式：当 `B21` 与 `g1` 非零时，细平衡等价于
    `B12 / B21 = g2 / g1`。 -/
theorem detailedBalance_iff_ratio {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hB21 : B21 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔ B12 / B21 = g2 / g1 := by
  unfold detailedBalance
  rw [div_eq_div_iff hB21 hg1, mul_comm B12 g1]

/-- Intrinsic per-sublevel form: for nonzero degeneracies, the
    degeneracy-weighted balance is equivalent to the equality of the intrinsic
    coefficients `B12 / g2 = B21 / g1`.

    内禀逐子能级形式：当两个简并度非零时，带简并度权重的平衡等价于内禀系数相等
    `B12 / g2 = B21 / g1`。 -/
theorem detailedBalance_iff_perSublevel_eq {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔
      perSublevelAbsorption g2 B12 = perSublevelEmission g1 B21 := by
  unfold detailedBalance perSublevelAbsorption perSublevelEmission
  rw [div_eq_div_iff hg2 hg1, mul_comm B12 g1, mul_comm B21 g2]

/-- Reduced-coefficient form: for nonzero degeneracies, detailed balance holds
    iff both B coefficients come from one and the same reduced coefficient `k`,
    namely `B12 = k / g1` and `B21 = k / g2`.  This exhibits the one remaining
    degree of freedom of the identity.

    约化系数形式：当两个简并度非零时，细平衡成立当且仅当两个 B 系数来自同一个
    约化系数 `k`，即 `B12 = k / g1` 且 `B21 = k / g2`。这显示该恒等式剩下的唯一
    一个自由度。 -/
theorem detailedBalance_iff_exists_reduced {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔
      ∃ k : ℝ, B12 = k / g1 ∧ B21 = k / g2 := by
  unfold detailedBalance
  constructor
  · intro h
    refine ⟨g1 * B12, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ B12 hg1]
    · rw [h, mul_div_cancel_left₀ B21 hg2]
  · rintro ⟨k, h12, h21⟩
    rw [h12, h21]
    field_simp

/-- Detailed balance is invariant under a common rescaling `c` of the two
    B coefficients: `g1 * B12 = g2 * B21` implies
    `g1 * (c * B12) = g2 * (c * B21)`.  Hence the identity constrains only the
    ratio of the coefficients, not their absolute magnitude.

    细平衡在两个 B 系数的共同缩放 `c` 下不变：`g1 * B12 = g2 * B21` 蕴含
    `g1 * (c * B12) = g2 * (c * B21)`。因此该恒等式只约束系数之比，不约束其
    绝对大小。 -/
theorem detailedBalance_scale {g1 g2 B12 B21 : ℝ} (c : ℝ)
    (h : detailedBalance g1 g2 B12 B21) :
    detailedBalance g1 g2 (c * B12) (c * B21) := by
  unfold detailedBalance at *
  calc
    g1 * (c * B12) = c * (g1 * B12) := by ring
    _ = c * (g2 * B21) := by rw [h]
    _ = g2 * (c * B21) := by ring

/-! ## Bundled interface: projections and unpacking -/

namespace TwoLevelEinstein

/-- The lower-level degeneracy of a bundled two-level system is nonzero; this
    is the explicit projection of the structure field `g1_pos`.

    打包两能级系统的下能级简并度非零；这是结构字段 `g1_pos` 的显式投影。 -/
theorem g1_ne_zero (E : TwoLevelEinstein) : E.g1 ≠ 0 :=
  ne_of_gt E.g1_pos

/-- The upper-level degeneracy of a bundled two-level system is nonzero.

    打包两能级系统的上能级简并度非零。 -/
theorem g2_ne_zero (E : TwoLevelEinstein) : E.g2 ≠ 0 :=
  ne_of_gt E.g2_pos

end TwoLevelEinstein

end Einstein
