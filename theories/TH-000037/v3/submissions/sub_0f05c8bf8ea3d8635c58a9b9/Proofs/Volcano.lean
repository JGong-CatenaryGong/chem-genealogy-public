/-
  Sabatier 原理（TH-000037）—— 证明层（第二部分：主定理与接口）

  中文：主定理 `sabatier_volcano` 汇总交点等式、全局最小性与唯一性，并给出关系分析所需的
        接口引理（具体参数实例的取值计算）。
  英文：The main theorem `sabatier_volcano` packages the intersection identity, global
        minimality, and uniqueness, together with interface lemmas for relation analysis
        (value computations on a concrete parameter instance).
-/
import Proofs

namespace ChemLean.Theory.Sabatier

open SabatierModel

noncomputable section

/-- **主定理（Sabatier 火山顶点）**：设上升分支 $\alpha_A x+\beta_A$、下降分支
    $\beta_B-\alpha_B x$，$\alpha_A>0$、$\alpha_B>0$，有效势垒取其较大者。
    则 (1) 两分支在 $\Delta E^*=(\beta_B-\beta_A)/(\alpha_A+\alpha_B)$ 处相等；
    (2) $\Delta E^*$ 是全局最小点；(3) 全局最小点唯一。
    **Main theorem (Sabatier volcano vertex)**: for the rising branch $\alpha_A x+\beta_A$ and
    falling branch $\beta_B-\alpha_B x$ with $\alpha_A>0$, $\alpha_B>0$, the effective barrier is
    their maximum. Then (1) the branches are equal at $\Delta E^*=(\beta_B-\beta_A)/(\alpha_A+\alpha_B)$;
    (2) $\Delta E^*$ is a global minimizer; (3) the global minimizer is unique. -/
theorem sabatier_volcano (M : SabatierModel) :
    M.risingBranch M.volcanoDescriptor = M.fallingBranch M.volcanoDescriptor ∧
    (∀ x : ℝ, M.effectiveBarrier M.volcanoDescriptor ≤ M.effectiveBarrier x) ∧
    (∀ y : ℝ, (∀ x : ℝ, M.effectiveBarrier y ≤ M.effectiveBarrier x) →
      y = M.volcanoDescriptor) :=
  ⟨branches_meet M, volcano_global_min M, optimum_unique M⟩

/-! ### 关系分析接口 / Relation-analysis interface -/

/-- 具体参数实例：$\alpha_A=1,\beta_A=0,\alpha_B=1,\beta_B=2$。 / Concrete instance. -/
def exampleModel : SabatierModel :=
  { alphaA := 1, alphaA_pos := by norm_num
    betaA := 0
    alphaB := 1, alphaB_pos := by norm_num
    betaB := 2 }

/-- 实例的描述符 $\Delta E^*=1$。 / The instance descriptor equals $1$. -/
theorem exampleModel_descriptor : exampleModel.volcanoDescriptor = 1 := by
  unfold exampleModel SabatierModel.volcanoDescriptor
  norm_num

/-- 实例的顶点值 $E_{\mathrm{eff}}(\Delta E^*)=1$。 / The vertex value is $1$. -/
theorem exampleModel_vertex_value : exampleModel.effectiveBarrier 1 = 1 := by
  unfold exampleModel SabatierModel.effectiveBarrier SabatierModel.risingBranch
    SabatierModel.fallingBranch
  norm_num

end

end ChemLean.Theory.Sabatier
