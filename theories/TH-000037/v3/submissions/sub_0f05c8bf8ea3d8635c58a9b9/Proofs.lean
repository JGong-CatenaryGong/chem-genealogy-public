/-
  Sabatier 原理（TH-000037）—— 证明层（第一部分）

  中文：分支系数和正性、交点处分支相等、全局最小性与唯一性的完整证明。
  英文：Complete proofs of positivity of the coefficient sum, equality of the branches at the
        volcano descriptor, global minimality, and uniqueness of the global minimizer.

  证明思路 / Proof strategy:
  * 交点等式由 `div_mul_cancel₀` 得到 $\Delta E^*(\alpha_A+\alpha_B)=\beta_B-\beta_A$，再线性组合。
  * 全局最小性：写 $g(x)=Rx-Fx=(\alpha_A+\alpha_B)(x-\Delta E^*)$。若 $x\le\Delta E^*$，
    则 $\alpha_A x\le\alpha_A\Delta E^*$，故 $R(x)\le R(\Delta E^*)=F(\Delta E^*)$，从而
    $\max(R x,F x)\ge R x$；若 $x\ge\Delta E^*$，则 $F(x)\le F(\Delta E^*)$。
    Writing $g=Rx-Fx=(\alpha_A+\alpha_B)(x-\Delta E^*)$, the branch that dominates on each side
    stays below the common value at $\Delta E^*$.
  * 唯一性：若 $y\neq\Delta E^*$，则至少一个分支在 $y$ 处严格大于交点值，故
    $E_{\mathrm{eff}}(y)>E_{\mathrm{eff}}(\Delta E^*)$，与最小性矛盾。
    If $y\neq\Delta E^*$ then some branch strictly exceeds the common value at $y$.

  备注 / Remark:
        本仓库不提供本地 `lakefile`；编译时 `import Definitions` / `import Statements` 由
        平台按同一提交的文件解析，`import Proofs` / `import Proofs.Volcano` 分别对应
        `Proofs.lean` 与 `Proofs/Volcano.lean`。
        The platform resolves the module imports from the submission; no lakefile is shipped.
-/
import Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemLean.Theory.Sabatier

open SabatierModel

noncomputable section

/-! ### 分支系数和 / Coefficient sum -/

/-- $\alpha_A+\alpha_B>0$。 / $\alpha_A+\alpha_B>0$. -/
theorem branchSum_pos (M : SabatierModel) : 0 < M.alphaA + M.alphaB :=
  add_pos M.alphaA_pos M.alphaB_pos

lemma alphaSum_ne_zero (M : SabatierModel) : M.alphaA + M.alphaB ≠ 0 :=
  ne_of_gt (branchSum_pos M)

/-- 描述符乘以系数和等于 $\beta_B-\beta_A$：
    $\Delta E^*(\alpha_A+\alpha_B)=\beta_B-\beta_A$。 -/
theorem volcanoDescriptor_mul_sum (M : SabatierModel) :
    M.volcanoDescriptor * (M.alphaA + M.alphaB) = M.betaB - M.betaA := by
  unfold SabatierModel.volcanoDescriptor
  exact div_mul_cancel₀ _ (alphaSum_ne_zero M)

/-- 分支差 $R(x)-F(x)=(\alpha_A+\alpha_B)(x-\Delta E^*)$。
    Branch gap $R(x)-F(x)=(\alpha_A+\alpha_B)(x-\Delta E^*)$. -/
theorem branch_gap (M : SabatierModel) (x : ℝ) :
    M.risingBranch x - M.fallingBranch x = (M.alphaA + M.alphaB) * (x - M.volcanoDescriptor) := by
  unfold SabatierModel.risingBranch SabatierModel.fallingBranch
  have h := volcanoDescriptor_mul_sum M
  rw [sub_eq_iff_eq_add]
  have hx : (M.alphaA + M.alphaB) * (x - M.volcanoDescriptor)
      = (M.alphaA + M.alphaB) * x - (M.alphaA + M.alphaB) * M.volcanoDescriptor := by ring
  rw [hx]
  nlinarith [h]

/-! ### 交点处分支相等 / Branches meet at the descriptor -/

/-- **交点等式**：$R(\Delta E^*)=F(\Delta E^*)$。
    **Equality at the intersection**: $R(\Delta E^*)=F(\Delta E^*)$. -/
theorem branches_meet (M : SabatierModel) :
    M.risingBranch M.volcanoDescriptor = M.fallingBranch M.volcanoDescriptor := by
  have h := branch_gap M M.volcanoDescriptor
  simp only [sub_self, mul_zero] at h
  linarith

/-- 交点处的共同值等于下降分支在描述符处的值。 / The common value at the descriptor. -/
theorem effectiveBarrier_descriptor (M : SabatierModel) :
    M.effectiveBarrier M.volcanoDescriptor = M.fallingBranch M.volcanoDescriptor := by
  unfold SabatierModel.effectiveBarrier
  rw [branches_meet, max_self]

/-- 约束版本（`max_lt_iff` 的显式提供，避免引入额外公理）：若两个分量都小于 $c$ 则 $\max<c$。 -/
theorem max_lt_of_lt {a b c : ℝ} (ha : a < c) (hb : b < c) : max a b < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-! ### 全局最小性 / Global minimality -/

/-- **火山顶点**：$\Delta E^*$ 是有效势垒的全局最小点。
    **Volcano vertex**: $\Delta E^*$ is a global minimizer of the effective barrier. -/
theorem volcano_global_min (M : SabatierModel) :
    ∀ x : ℝ, M.effectiveBarrier M.volcanoDescriptor ≤ M.effectiveBarrier x := by
  intro x
  have hmeet := branches_meet M
  unfold SabatierModel.effectiveBarrier
  rw [hmeet, max_self]
  -- 目标：$F(\Delta E^*)\le\max(R(x),F(x))$，并按 $x$ 与 $\Delta E^*$ 的大小分情形。
  rcases le_total x M.volcanoDescriptor with hx | hx
  · -- 左侧：$x\le\Delta E^*$，故 $F(x)\ge F(\Delta E^*)$；$\max$ 的右分量即可。
    have hFle : M.fallingBranch x ≥ M.fallingBranch M.volcanoDescriptor := by
      unfold SabatierModel.fallingBranch
      have h : M.alphaB * x ≤ M.alphaB * M.volcanoDescriptor :=
        mul_le_mul_of_nonneg_left hx (le_of_lt M.alphaB_pos)
      linarith
    exact le_max_of_le_right hFle
  · -- 右侧：$\Delta E^*\le x$，故 $R(x)\ge R(\Delta E^*)$；$\max$ 的左分量即可。
    have hRge : M.risingBranch x ≥ M.risingBranch M.volcanoDescriptor := by
      unfold SabatierModel.risingBranch
      have h : M.alphaA * M.volcanoDescriptor ≤ M.alphaA * x :=
        mul_le_mul_of_nonneg_left hx (le_of_lt M.alphaA_pos)
      linarith
    exact le_max_of_le_left (le_trans (le_of_eq hmeet.symm) hRge)

/-! ### 唯一性 / Uniqueness -/

/-- **严格性**：在 $\Delta E^*$ 之外，有效势垒严格大于顶点值。
    **Strictness**: away from $\Delta E^*$ the barrier strictly exceeds the vertex value. -/
theorem volcano_strict_away (M : SabatierModel) :
    ∀ x : ℝ, x ≠ M.volcanoDescriptor →
      M.effectiveBarrier M.volcanoDescriptor < M.effectiveBarrier x := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hcase | hcase
  · -- $x<k$：在 $x$ 处 $E_{\mathrm{eff}}(x)\ge F(x)=F(k)+(\alpha_B)(k-x)>F(k)$，且 $F(k)=E_{\mathrm{eff}}(k)$。
    have hFk : M.fallingBranch M.volcanoDescriptor = M.effectiveBarrier M.volcanoDescriptor :=
      (effectiveBarrier_descriptor M).symm
    have hlt : M.fallingBranch M.volcanoDescriptor < M.fallingBranch x := by
      unfold SabatierModel.fallingBranch
      have := mul_lt_mul_of_pos_left hcase M.alphaB_pos
      linarith
    have hle : M.fallingBranch x ≤ M.effectiveBarrier x := by
      unfold SabatierModel.effectiveBarrier
      exact le_max_right _ _
    linarith
  · -- $k<x$：在 $x$ 处 $E_{\mathrm{eff}}(x)\ge R(x)=R(k)+(\alpha_A)(x-k)>R(k)$，且 $R(k)=E_{\mathrm{eff}}(k)$。
    have hRk : M.risingBranch M.volcanoDescriptor = M.effectiveBarrier M.volcanoDescriptor := by
      rw [branches_meet M]; exact (effectiveBarrier_descriptor M).symm
    have hlt : M.risingBranch M.volcanoDescriptor < M.risingBranch x := by
      unfold SabatierModel.risingBranch
      have := mul_lt_mul_of_pos_left hcase M.alphaA_pos
      linarith
    have hle : M.risingBranch x ≤ M.effectiveBarrier x := by
      unfold SabatierModel.effectiveBarrier
      exact le_max_left _ _
    linarith

/-- **最小点唯一**：任何全局最小点都等于 $\Delta E^*$。
    **Unique minimizer**: every global minimizer equals $\Delta E^*$. -/
theorem optimum_unique (M : SabatierModel) :
    ∀ y : ℝ, (∀ x : ℝ, M.effectiveBarrier y ≤ M.effectiveBarrier x) →
      y = M.volcanoDescriptor := by
  intro y hy
  by_contra hne
  have hlt := volcano_strict_away M y hne
  have hle : M.effectiveBarrier y ≤ M.effectiveBarrier M.volcanoDescriptor := hy _
  linarith

end

end ChemLean.Theory.Sabatier
