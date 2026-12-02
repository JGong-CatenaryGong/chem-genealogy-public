/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Statements module: the results claimed by the Theory Card.

  Theory Card (statement_zh): 对具有重组能 λ>0、反应自由能 ΔG° 的两条抛物线
  自由能面，Marcus 活化自由能为 `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`。因此 `ΔG‡=0`
  当且仅当 `ΔG°=−λ`。该结论是二抛物线模型的代数活化关系，并不单独断言所有
  电子转移反应具有同一重组能，也不保证反转区在额外条件之外一定可观测。

  Theory Card (statement_en): For parabolic reactant and product free-energy
  surfaces with reorganization energy λ>0 and reaction free energy ΔG°, the
  Marcus activation free energy is `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`. Therefore
  `ΔG‡=0` if and only if `ΔG°=-λ`. This is the algebraic activation relation
  for the two-parabola model; it does not by itself assert that every
  electron-transfer reaction follows the same reorganization energy or that
  the inverted region is observable without additional assumptions.

  Results:
  * `activationRelation` — primary result: `x‡ = (λ+ΔG°)/(2λ)` is a common
    point of the two parabolas, `ΔG‡ = (λ+ΔG°)²/(4λ)`, and `ΔG‡ = 0` iff
    `ΔG° = −λ`;
  * `activationFreeEnergy_eq_formula` (in `Proofs.Algebra`) — the Marcus
    formula;
  * `activationFreeEnergy_eq_zero_iff` (in `Proofs.Algebra`) — the
    barrierless-point criterion;
  * `invertedRegion`, `normalRegion` (in `Proofs`) — the monotonicity on
    either side of the barrierless point;
  * concrete non-triviality witnesses in `Marcus.Examples`.

  The card explicitly does not claim that all electron-transfer reactions
  share the same reorganization energy, nor that the inverted region is
  observable. Those boundaries are reported in `report.json`
  (`premise_gaps`, `limitations`) and are not encoded as hypotheses of the
  algebraic results. No physical bridge premise is introduced.
-/
import Proofs

namespace Marcus

/-- 主定理（中文）：设重组能 `λ > 0`，反应自由能 `ΔG°` 任意。则
`x‡ = (λ+ΔG°)/(2λ)` 是两条抛物线自由能面的公共点；
Marcus 活化自由能满足 `ΔG‡ = (λ+ΔG°)²/(4λ)`；并且
`ΔG‡ = 0 ↔ ΔG° = −λ`。这把卡片中的两抛物线模型、活化自由能公式与
无垒点判据合并为一个关系相关的定理。

Primary theorem: let the reorganization energy satisfy `λ > 0` and let the
reaction free energy `ΔG°` be arbitrary. Then `x‡ = (λ+ΔG°)/(2λ)` is a
common point of the two parabolic free-energy surfaces; the Marcus
activation free energy satisfies `ΔG‡ = (λ+ΔG°)²/(4λ)`; and
`ΔG‡ = 0 ↔ ΔG° = −λ`. This packages the card's two-parabola model, the
activation-free-energy formula, and the barrierless criterion into one
relation-relevant theorem. -/
theorem activationRelation {lam dG : ℝ} (hlam : 0 < lam) :
    reactantSurface lam (crossingPoint lam dG) =
        productSurface lam dG (crossingPoint lam dG) ∧
      activationFreeEnergy lam dG = (lam + dG) ^ 2 / (4 * lam) ∧
      (activationFreeEnergy lam dG = 0 ↔ dG = -lam) := by
  refine ⟨?_, ?_, ?_⟩
  · exact crossingPoint_intersection (ne_of_gt hlam)
  · exact activationFreeEnergy_eq_formula (ne_of_gt hlam)
  · exact activationFreeEnergy_eq_zero_iff hlam

namespace Examples

/-! ## Concrete non-triviality witnesses -/

/-- 中文：取 `λ = 4`、`ΔG° = −8`，交点 `x‡ = −1/2` 位于两条抛物线上，
交点处反应物面高度为 `1`。

English: for `λ = 4` and `ΔG° = −8`, the crossing `x‡ = −1/2` lies on both
parabolas with reactant-surface height `1`. -/
theorem example_intersection_four_neg_eight :
    reactantSurface 4 (crossingPoint 4 (-8)) =
      productSurface 4 (-8) (crossingPoint 4 (-8)) := by
  norm_num [reactantSurface, productSurface, crossingPoint]

/-- 中文：同一实例的交点高度值为 `1`。

English: the crossing height for the same instance is `1`. -/
theorem example_intersection_value :
    reactantSurface 4 (crossingPoint 4 (-8)) = 1 := by
  norm_num [reactantSurface, crossingPoint]

/-- 中文：`λ = 4`、`ΔG° = −1` 时 `ΔG‡ = 9/16`，是一个非零非平凡值。

English: for `λ = 4` and `ΔG° = −1`, `ΔG‡ = 9/16`, a nontrivial nonzero
value. -/
theorem example_barrier_four_neg_one : barrier 4 (-1) = 9 / 16 := by
  norm_num [barrier]

/-- 中文：`λ = 4`、`ΔG° = −8` 时 `ΔG‡ = 1`，与 `ΔG° = −1` 的值不同，
说明结果确实依赖反应自由能。

English: for `λ = 4` and `ΔG° = −8`, `ΔG‡ = 1`, different from the value at
`ΔG° = −1`, witnessing genuine dependence on the reaction free energy. -/
theorem example_barrier_four_neg_eight : barrier 4 (-8) = 1 := by
  norm_num [barrier]

/-- 中文：`λ = 4`、`ΔG° = −4` 时 `ΔG‡ = 0`，即无垒点。

English: for `λ = 4` and `ΔG° = −4`, `ΔG‡ = 0`, the barrierless point. -/
theorem example_barrier_four_neg_four : barrier 4 (-4) = 0 := by
  norm_num [barrier]

/-- 中文：零驱动力处 `ΔG‡ = λ/4`；取 `λ = 1` 得 `1/4`。

English: at zero driving force `ΔG‡ = λ/4`; for `λ = 1` this is `1/4`. -/
theorem example_barrier_one_zero : barrier 1 0 = 1 / 4 := by
  norm_num [barrier]

/-- 中文：反转区实例：`ΔG° = −8` 比 `ΔG° = −1` 驱动力更强，但
`ΔG‡(−8) = 1 > 9/16 = ΔG‡(−1)`。

English: inverted-region instance: `ΔG° = −8` is a stronger driving force
than `ΔG° = −1`, yet `ΔG‡(−8) = 1 > 9/16 = ΔG‡(−1)`. -/
theorem example_barrier_strictAnti : barrier 4 (-8) > barrier 4 (-1) := by
  norm_num [barrier]

/-- 中文：`ΔG° = −1` 不是无垒点：`barrier 4 (−1) ≠ 0`，
说明无垒条件不是普遍成立的。

English: `ΔG° = −1` is not the barrierless point: `barrier 4 (−1) ≠ 0`, so
the barrierless condition is not automatic. -/
theorem example_barrier_ne_zero : barrier 4 (-1) ≠ 0 := by
  norm_num [barrier]

/-- 中文：主定理在 `λ = 4`、`ΔG° = −4` 上的实例：活化自由能为零，
且无垒点判据给出 `−4 = −4`。这证明主定理的前提可满足、结论非空。

English: instance of the primary theorem at `λ = 4`, `ΔG° = −4`: the
activation free energy vanishes and the barrierless criterion yields
`−4 = −4`. This witnesses that the primary theorem has satisfiable
hypotheses and a nonvacuous conclusion. -/
theorem example_primary_instance :
    activationFreeEnergy 4 (-4) = 0 ∧
      (activationFreeEnergy 4 (-4) = 0 ↔ (-4 : ℝ) = -(4 : ℝ)) := by
  have h := activationRelation (lam := 4) (dG := -4) (by norm_num)
  exact ⟨h.2.2.mpr rfl, h.2.2⟩

end Examples

end Marcus
