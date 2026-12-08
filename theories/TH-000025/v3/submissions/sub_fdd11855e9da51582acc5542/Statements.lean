/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Statements module.

  This module states the theory card's assertion as a machine-checked theorem
  and records its equivalent formulations:

  * `absorptionCoefficient_eq_iff` — the card's biconditional: for `g1 ≠ 0`,
    the absorption coefficient `(g2 / g1) * B21` equals `B12` if and only if
    `g1 * B12 = g2 * B21`.
  * `absorptionCoefficient_eq_iff_ratio` — the same statement in the textbook
    ratio form `B12 / B21 = g2 / g1`.
  * `TwoLevelEinstein.absorptionCoefficient_eq_iff` — the bundled version whose
    positivity fields are discharged through the explicit projections
    `TwoLevelEinstein.g1_ne_zero` / `g2_ne_zero`.
  * `ensemble_absorptionCoefficient_eq_iff` — instantiation on the shared kernel
    canonical ensemble `ChemLean.Kernel.DiscreteEnsemble (Fin 2)`, whose
    `degeneracy_pos` field supplies the non-vanishing condition.
  * `nontriviality_*` — concrete witnesses showing that the biconditional is
    satisfiable, that it can fail, and that it is not the empty relation.

  No photochemical quantum yield, no kinetic model and no spontaneous-emission
  `A21` relation is asserted; the card explicitly leaves those to additional
  kinetic assumptions.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，陈述模块。

  本模块把理论卡的断言陈述为机器可检验定理，并记录其等价形式：

  * `absorptionCoefficient_eq_iff` —— 卡片双条件句：当 `g1 ≠ 0` 时，吸收系数
    `(g2 / g1) * B21` 等于 `B12` 当且仅当 `g1 * B12 = g2 * B21`。
  * `absorptionCoefficient_eq_iff_ratio` —— 同一陈述的教科书比值形式
    `B12 / B21 = g2 / g1`。
  * `TwoLevelEinstein.absorptionCoefficient_eq_iff` —— 打包版本，其正性字段通过
    显式投影 `TwoLevelEinstein.g1_ne_zero` / `g2_ne_zero` 解包。
  * `ensemble_absorptionCoefficient_eq_iff` —— 在共享 kernel 正则系综
    `ChemLean.Kernel.DiscreteEnsemble (Fin 2)` 上的实例化，其
    `degeneracy_pos` 字段提供非零条件。
  * `nontriviality_*` —— 具体见证，说明该双条件句可满足、可以失败、且不是空关系。

  本模块不声称光化学量子产率、动力学模型或自发辐射 `A21` 的关系；卡片明确把这些
  留给额外的动力学假设。
-/
import Proofs

open ChemLean.Kernel

namespace Einstein

/-! ## The theory card's biconditional -/

/-- **Main theorem (card statement).**  For two levels with degeneracies
    `g1`, `g2` and Einstein coefficients `B12` (absorption) and `B21`
    (stimulated emission), the absorption coefficient defined by the card as
    `(g2 / g1) * B21` equals `B12` if and only if `g1 * B12 = g2 * B21`, the
    degeneracy-weighted detailed-balance relation.  The only side condition is
    `g1 ≠ 0`, needed because `g1` occurs in the denominator; the card's
    degeneracies are positive multiplicities, so this always holds for a
    physical level (see `report.json` premise gaps).

    **主定理（卡片陈述）。** 对简并度 `g1`、`g2` 与 Einstein 系数 `B12`（吸收）、
    `B21`（受激发射），卡片定义的吸收系数 `(g2 / g1) * B21` 等于 `B12` 当且仅当
    `g1 * B12 = g2 * B21`，即带简并度权重的细致平衡关系。唯一的附加条件是
    `g1 ≠ 0`（因为 `g1` 出现在分母）；卡片的简并度是正的多重度，故对物理能级
    自动成立（见 `report.json` 的 premise gaps）。 -/
theorem absorptionCoefficient_eq_iff {g1 g2 B12 B21 : ℝ} (hg1 : g1 ≠ 0) :
    absorptionCoefficient g1 g2 B21 = B12 ↔ detailedBalance g1 g2 B12 B21 := by
  constructor
  · exact detailedBalance_of_absorptionCoefficient_eq hg1
  · exact absorptionCoefficient_eq_of_detailedBalance hg1

/-- The card's biconditional in the textbook ratio form: for nonzero `g1` and
    `B21`, `(g2 / g1) * B21 = B12` iff `B12 / B21 = g2 / g1`.

    卡片双条件句的教科书比值形式：当 `g1` 与 `B21` 非零时，
    `(g2 / g1) * B21 = B12` 当且仅当 `B12 / B21 = g2 / g1`。 -/
theorem absorptionCoefficient_eq_iff_ratio {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hB21 : B21 ≠ 0) :
    absorptionCoefficient g1 g2 B21 = B12 ↔ B12 / B21 = g2 / g1 :=
  (absorptionCoefficient_eq_iff hg1).trans (detailedBalance_iff_ratio hg1 hB21)

/-! ## Bundled and kernel-instantiated forms -/

namespace TwoLevelEinstein

/-- The card statement for a bundled two-level system.  The side condition
    `g1 ≠ 0` is discharged by the projection `g1_ne_zero`, so this theorem is
    the interface-level form of `Einstein.absorptionCoefficient_eq_iff` for
    structures carrying degeneracy positivity.

    打包两能级系统的卡片陈述。附加条件 `g1 ≠ 0` 由投影 `g1_ne_zero` 解包，因此
    本定理是 `Einstein.absorptionCoefficient_eq_iff` 在承载简并度正性的结构上的
    接口层形式。 -/
theorem absorptionCoefficient_eq_iff (E : TwoLevelEinstein) :
    E.absorptionCoefficient = E.B12 ↔ E.isDetailedBalanced := by
  unfold absorptionCoefficient isDetailedBalanced
  exact Einstein.absorptionCoefficient_eq_iff (ne_of_gt E.g1_pos)

end TwoLevelEinstein

/-- Instantiation on the shared kernel canonical ensemble over two levels.  The
    kernel field `DiscreteEnsemble.degeneracy_pos` supplies positivity of both
    degeneracies, so the card's biconditional holds without further hypotheses
    on the ensemble.

    在两能级上的共享 kernel 正则系综上实例化。kernel 字段
    `DiscreteEnsemble.degeneracy_pos` 提供两个简并度的正性，因此卡片双条件句对
    该系综无需额外假设即成立。 -/
theorem ensemble_absorptionCoefficient_eq_iff (E : DiscreteEnsemble (Fin 2))
    (B12 B21 : ℝ) :
    absorptionCoefficient (E.degeneracy 0) (E.degeneracy 1) B21 = B12 ↔
      detailedBalance (E.degeneracy 0) (E.degeneracy 1) B12 B21 :=
  absorptionCoefficient_eq_iff (ne_of_gt (E.degeneracy_pos 0))

/-! ## Non-triviality witnesses -/

/-- Satisfiability witness: with `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 2`, both
    the card's coefficient identity and detailed balance hold.  This shows that
    the hypotheses of the main theorem are simultaneously satisfiable.

    可满足性见证：取 `g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 2`，卡片系数恒等式与
    细平衡同时成立。这说明主定理的假设可同时满足。 -/
theorem nontriviality_witness :
    absorptionCoefficient 2 1 2 = (1 : ℝ) ∧ detailedBalance 2 1 1 2 := by
  constructor <;> norm_num [absorptionCoefficient, detailedBalance]

/-- Failure witness: with `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 1`, the card's
    absorption coefficient is `1 / 2 ≠ 1` and detailed balance fails.  This
    shows that the biconditional has content in both directions and is not
    satisfied by every quadruple.

    失败见证：取 `g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 1`，卡片吸收系数为
    `1 / 2 ≠ 1`，细平衡不成立。这说明双条件句两个方向都有内容，并非任意四元组
    都满足。 -/
theorem nontriviality_counterexample :
    absorptionCoefficient 2 1 1 ≠ (1 : ℝ) ∧ ¬ detailedBalance 2 1 1 1 := by
  constructor <;> norm_num [absorptionCoefficient, detailedBalance]

/-- Non-vacuity witness: detailed balance has a solution with both B
    coefficients nonzero, so the relation is not the empty relation.

    非空性见证：细平衡存在两个 B 系数都非零的解，故该关系不是空关系。 -/
theorem nontriviality_nonvacuous :
    ∃ g1 g2 B12 B21 : ℝ,
      detailedBalance g1 g2 B12 B21 ∧ B12 ≠ 0 ∧ B21 ≠ 0 :=
  ⟨2, 1, 1, 2, by norm_num [detailedBalance], by norm_num, by norm_num⟩

end Einstein
