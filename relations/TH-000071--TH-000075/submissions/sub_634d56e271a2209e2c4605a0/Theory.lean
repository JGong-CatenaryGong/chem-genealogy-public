/-
  Bundled form of the EDEN ⟷ PESStat relation.

  EDEN ⟷ PESStat 关系的打包形式。
-/
import Proofs

noncomputable section
open scoped BigOperators

namespace ChemRelation

open PESStat

/-- 主定理：对任意非冗余内自由度数与任意二次模型，一阶力平衡、模态能量的
    精确二次式、负曲率下降方向、一阶不足与二阶分类同时成立。

    Main theorem: for every number of nonredundant internal degrees of freedom
    and every quadratic model, first-order force balance, the exact quadratic
    mode energy, negative-curvature descent, the insufficiency of first order
    and the second-order classification hold together. -/
theorem theory_summary (n : ℕ) (M : StationaryModel n) : Result n M :=
  Result_proof n M

/-- 组合包：把 EDEN 的一阶条件与 PESStat 的二阶分类放在同一个命题里。

    Composed bundle: EDEN's first-order condition and PESStat's second-order
    classification in one proposition. -/
theorem composed_bundle (n : ℕ) (M : StationaryModel n) :
    ForceBalanced M ∧ (M.IsPositiveDefinite → M.IsLocalMinimum) ∧
      ((∃ i : Fin n, M.curvature i < 0) → ¬ M.IsLocalMinimum) := by
  obtain ⟨hb, _, _, hins, hcls⟩ := Result_proof n M
  exact ⟨hb, hcls, fun hneg => hins hb hneg⟩

end ChemRelation
