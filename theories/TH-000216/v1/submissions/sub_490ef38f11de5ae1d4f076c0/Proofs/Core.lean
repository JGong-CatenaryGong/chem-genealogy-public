/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Core.lean — 选择准则与二阶尾项的代数定理 /
  algebraic theorems for the selection rule and the second-order tail

  【中文】本模块证明：
  * `accepts_iff` / `not_accepts_iff`：阈值选择准则与其否定的精确刻画；
  * `accepts_mono`：阈值增大时接受集只会缩小（单调性）；
  * `deltaE2_nonpos_of_diag_gt` / `deltaE2_nonneg_of_diag_lt`：二阶贡献的符号由
    所有分母的符号决定，而不是恒为负；
  * `rejected_residual_abs_sum_le`：被拒绝的连通外部行列式的二阶贡献之和的绝对值
    不超过“阈值 × 被拒绝行列式个数”。这是选择准则对剩余二阶误差的直接控制，
    也是主定理；
  * `ePT2_split`：外部二阶估计可拆成“被接受部分 + 被拒绝部分”；
  * `ePT2Total_eq`：总估计 $E_0+E_{\mathrm{PT2}}$ 的定义展开。

  【English】This module proves:
  * `accepts_iff` / `not_accepts_iff`: exact characterizations of the threshold rule
    and its negation;
  * `accepts_mono`: increasing the threshold can only shrink the accepted set
    (monotonicity);
  * `deltaE2_nonpos_of_diag_gt` / `deltaE2_nonneg_of_diag_lt`: the sign of the
    second-order contribution is determined by the signs of all denominators, not
    universally negative;
  * `rejected_residual_abs_sum_le`: the absolute value of the sum of second-order
    contributions of rejected connected external determinants is at most
    “threshold × number of rejected determinants”. This is the direct control of the
    residual second-order error by the selection rule, and is the main theorem;
  * `ePT2_split`: the external second-order estimate splits into an accepted part and
    a rejected part;
  * `ePT2Total_eq`: definitional unfolding of the total estimate
    $E_0+E_{\mathrm{PT2}}$.
-/
import Definitions

open scoped BigOperators
open Classical

namespace SCI
namespace Internal

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

theorem accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    M.accepts θ I ↔ θ < |M.deltaE2 I| :=
  Iff.rfl

theorem not_accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    ¬ M.accepts θ I ↔ |M.deltaE2 I| ≤ θ :=
  not_lt

theorem accepts_mono (M : EpsteinNesbetModel Ref Ext) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (I : Ext) (hacc : M.accepts θ₂ I) : M.accepts θ₁ I :=
  lt_of_le_of_lt h hacc

theorem deltaE2_nonpos_of_diag_gt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.refEnergy P < M.diag I) : M.deltaE2 I ≤ 0 := by
  unfold EpsteinNesbetModel.deltaE2
  apply Finset.sum_nonpos
  intro P _
  have hden : M.refEnergy P - M.diag I < 0 := sub_neg.mpr (h P)
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hden)

theorem deltaE2_nonneg_of_diag_lt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.diag I < M.refEnergy P) : 0 ≤ M.deltaE2 I := by
  unfold EpsteinNesbetModel.deltaE2
  apply Finset.sum_nonneg
  intro P _
  have hden : 0 < M.refEnergy P - M.diag I := sub_pos.mpr (h P)
  exact div_nonneg (sq_nonneg _) (le_of_lt hden)

/-- 【中文】主定理：被选择准则拒绝的连通外部行列式，其二阶贡献之和的绝对值不超过
阈值乘以被拒绝行列式的个数：
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
[English] Main theorem: for connected external determinants rejected by the selection
rule, the absolute value of their total second-order contribution is at most the
threshold times the number of rejected determinants:
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$ -/
theorem rejected_residual_abs_sum_le (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I| ≤ θ * (M.rejectedConnDet θ).card := by
  calc
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I|
        ≤ ∑ I ∈ M.rejectedConnDet θ, |M.deltaE2 I| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ M.rejectedConnDet θ, θ := by
          apply Finset.sum_le_sum
          intro I hI
          have hrej : ¬ M.accepts θ I := (Finset.mem_filter.mp hI).2
          exact le_of_not_gt hrej
    _ = θ * (M.rejectedConnDet θ).card := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- 【中文】外部二阶估计的分解：
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$
[English] Decomposition of the external second-order estimate:
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$ -/
theorem ePT2_split (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    M.ePT2 = (∑ I ∈ M.selectedConnDet θ, M.deltaE2 I)
      + ∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I := by
  unfold EpsteinNesbetModel.ePT2 EpsteinNesbetModel.selectedConnDet
    EpsteinNesbetModel.rejectedConnDet
  rw [Finset.sum_filter_add_sum_filter_not]

theorem ePT2Total_eq (M : EpsteinNesbetModel Ref Ext) (E0 : ℝ) :
    M.ePT2Total E0 = E0 + M.ePT2 :=
  rfl

end Internal
end SCI
