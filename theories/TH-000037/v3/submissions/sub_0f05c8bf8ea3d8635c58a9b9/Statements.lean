/-
  Sabatier 原理（TH-000037）—— 陈述层

  中文：本文件把 Theory Card 的三个结论各陈述为取值于 `Prop` 的定义：
        交点处两分支相等；交点处取到有效势垒的全局最小值；该全局最小值点唯一。
        可执行定理与证明见 `Proofs.lean` 与 `Proofs/Volcano.lean`，定理名与陈述一一对应。
  英文：This file states the three consequences of the Theory Card as `Prop`-valued definitions:
        the branches are equal at the intersection; the effective barrier attains its global
        minimum there; that global minimizer is unique. The executable theorems and proofs live
        in `Proofs.lean` and `Proofs/Volcano.lean`, with matching names.
-/
import Definitions

namespace ChemLean.Theory.Sabatier

noncomputable section

/-- 分支系数和为正：$\alpha_A+\alpha_B>0$。 / Positivity of the coefficient sum. -/
def branchSum_pos_statement (M : SabatierModel) : Prop :=
  0 < M.alphaA + M.alphaB

open SabatierModel in
/-- 交点处两分支相等：$R(\Delta E^*)=F(\Delta E^*)$。 / Equality of the branches at $\Delta E^*$. -/
def branches_meet_statement (M : SabatierModel) : Prop :=
  M.risingBranch M.volcanoDescriptor = M.fallingBranch M.volcanoDescriptor

open SabatierModel in
/-- $\Delta E^*$ 是有效势垒的全局最小点：$\forall x,\ E_{\mathrm{eff}}(\Delta E^*)\le E_{\mathrm{eff}}(x)$。
    $\Delta E^*$ is a global minimizer of the effective barrier. -/
def optimum_statement (M : SabatierModel) : Prop :=
  ∀ x : ℝ, M.effectiveBarrier M.volcanoDescriptor ≤ M.effectiveBarrier x

open SabatierModel in
/-- 全局最小点唯一：任何全局最小点都等于 $\Delta E^*$。
    Uniqueness of the global minimizer: every global minimizer equals $\Delta E^*$. -/
def optimum_unique_statement (M : SabatierModel) : Prop :=
  ∀ y : ℝ, (∀ x : ℝ, M.effectiveBarrier y ≤ M.effectiveBarrier x) → y = M.volcanoDescriptor

end

end ChemLean.Theory.Sabatier
