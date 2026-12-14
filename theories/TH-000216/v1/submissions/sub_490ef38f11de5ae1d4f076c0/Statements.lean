/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块逐条对应 Theory Card 的公开陈述：
  1. Epstein–Nesbet 二阶能量贡献
     $\Delta E_I^{(2)}=\sum_{P}|\langle D_I|H|P\rangle|^2/(E_P-H_{II})$ 的定义与
     阈值选择准则（`deltaE2`、`accepts`、`accepts_iff`、`not_accepts_iff`、
     `accepts_mono`）；
  2. 二阶贡献的符号由分母符号决定（`deltaE2_nonpos_of_diag_gt`、
     `deltaE2_nonneg_of_diag_lt`）；
  3. 被拒绝行列式的剩余二阶尾项满足
     $|\sum_{\mathrm{rejected}}\Delta E_I^{(2)}|\le\theta\,|\mathrm{rejected}|$
     （主定理 `rejected_residual_abs_sum_le`）；
  4. 外部二阶估计 $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$
     的分解（`ePT2_split`）；
  5. 所选子空间的变分能量是全 CI 基态能量的上界
     （`variational_selected_subspace_ge_ground`），扩大空间只会降低变分能量
     （`variational_enlargement_le`），有限维下该 Rayleigh 商下确界就是基态本征值
     （`variational_ground_is_eigenvalue`），且参考子空间包含于所选扩大空间
     （`referenceSubspace_le_selectedSubspace`）；
  6. 二阶估计不是严格误差界（`ePT2_not_a_bound`），并且省略了外部行列式之间的
     耦合（`ePT2_omits_external_coupling`）。

  【English】This module mirrors the public statements of the Theory Card clause by
  clause:
  1. the definition of the Epstein–Nesbet second-order energy contribution
     $\Delta E_I^{(2)}=\sum_{P}|\langle D_I|H|P\rangle|^2/(E_P-H_{II})$ and the
     threshold selection rule (`deltaE2`, `accepts`, `accepts_iff`,
     `not_accepts_iff`, `accepts_mono`);
  2. the sign of the second-order contribution is determined by the signs of the
     denominators (`deltaE2_nonpos_of_diag_gt`, `deltaE2_nonneg_of_diag_lt`);
  3. the residual second-order tail of rejected determinants satisfies
     $|\sum_{\mathrm{rejected}}\Delta E_I^{(2)}|\le\theta\,|\mathrm{rejected}|$
     (main theorem `rejected_residual_abs_sum_le`);
  4. the decomposition of the external second-order estimate
     $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$ (`ePT2_split`);
  5. the variational energy of the selected subspace is an upper bound to the full-CI
     ground-state energy (`variational_selected_subspace_ge_ground`); enlarging the
     space can only lower the variational energy (`variational_enlargement_le`); in
     finite dimension the Rayleigh-quotient infimum is the ground-state eigenvalue
     (`variational_ground_is_eigenvalue`); and the reference subspace is contained in
     the selected enlarged subspace (`referenceSubspace_le_selectedSubspace`);
  6. the second-order estimate is not a strict error bound (`ePT2_not_a_bound`) and
     omits the couplings among external determinants
     (`ePT2_omits_external_coupling`).
-/
import Proofs

open scoped BigOperators
open Classical

namespace SCI

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

/-- 【中文】**选择准则的刻画**：阈值 `θ` 接受外部行列式 `I` 当且仅当
$|\Delta E_I^{(2)}|>\theta$。
[English] **Characterization of the selection rule**: threshold `θ` accepts the
external determinant `I` iff $|\Delta E_I^{(2)}|>\theta$. -/
theorem accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    M.accepts θ I ↔ θ < |M.deltaE2 I| :=
  Internal.accepts_iff M θ I

/-- 【中文】**被拒绝的刻画**：`I` 未被接受当且仅当
$|\Delta E_I^{(2)}|\le\theta$。
[English] **Characterization of rejection**: `I` is not accepted iff
$|\Delta E_I^{(2)}|\le\theta$. -/
theorem not_accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    ¬ M.accepts θ I ↔ |M.deltaE2 I| ≤ θ :=
  Internal.not_accepts_iff M θ I

/-- 【中文】**选择准则的单调性**：若 `θ₁ ≤ θ₂`，则被 `θ₂` 接受的每个行列式也被
`θ₁` 接受。
[English] **Monotonicity of the selection rule**: if `θ₁ ≤ θ₂`, every determinant
accepted at `θ₂` is also accepted at `θ₁`. -/
theorem accepts_mono (M : EpsteinNesbetModel Ref Ext) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (I : Ext) (hacc : M.accepts θ₂ I) : M.accepts θ₁ I :=
  Internal.accepts_mono M h I hacc

/-- 【中文】**负号情形**：若所有参考能量都低于外部对角元，则二阶贡献非正：
$\Delta E_I^{(2)}\le0$。
[English] **Negative-denominator case**: if every reference energy lies below the
external diagonal element, the second-order contribution is nonpositive:
$\Delta E_I^{(2)}\le0$. -/
theorem deltaE2_nonpos_of_diag_gt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.refEnergy P < M.diag I) : M.deltaE2 I ≤ 0 :=
  Internal.deltaE2_nonpos_of_diag_gt M I h

/-- 【中文】**正号情形**：若每个参考能量都高于外部对角元，则二阶贡献非负：
$0\le\Delta E_I^{(2)}$。
[English] **Positive-denominator case**: if every reference energy lies above the
external diagonal element, the second-order contribution is nonnegative:
$0\le\Delta E_I^{(2)}$. -/
theorem deltaE2_nonneg_of_diag_lt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.diag I < M.refEnergy P) : 0 ≤ M.deltaE2 I :=
  Internal.deltaE2_nonneg_of_diag_lt M I h

/-- 【中文】**主定理：被拒绝行列式的剩余二阶尾项界**。设 `Ref`、`Ext` 为有限类型，
`M` 是满足所有分母非零的 Epstein–Nesbet 模型，`θ` 为选择阈值。则被拒绝的连通外部
行列式的二阶贡献之和满足
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
这就是“同一公式估计剩余二阶误差”的定量内容：阈值直接控制未被选入变分空间的
二阶尾项总量。

[English] **Main theorem: residual second-order tail bound for rejected
determinants.** Let `Ref` and `Ext` be finite types, `M` an Epstein–Nesbet model with
all denominators nonzero, and `θ` the selection threshold. Then the sum of the
second-order contributions of rejected connected external determinants satisfies
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
This is the quantitative content of “the same formula estimates the residual
second-order error”: the threshold directly controls the total second-order tail that
is not included in the variational space. -/
theorem rejected_residual_abs_sum_le (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I| ≤ θ * (M.rejectedConnDet θ).card :=
  Internal.rejected_residual_abs_sum_le M θ

/-- 【中文】**外部二阶估计的分解**：
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$
[English] **Decomposition of the external second-order estimate**:
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$ -/
theorem ePT2_split (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    M.ePT2 = (∑ I ∈ M.selectedConnDet θ, M.deltaE2 I)
      + ∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I :=
  Internal.ePT2_split M θ

/-- 【中文】**变分上界（Rayleigh–Ritz）**：设 `T` 是实内积空间上的连续线性算子，
`S` 是非平凡子空间。则全空间 Rayleigh 商的下确界不超过 `S` 上 Rayleigh 商的下确界：
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
在全 CI 语境中，左边是全 CI 基态能量，右边是所选子空间对角化得到的变分能量，
因此后者是前者的上界。

[English] **Variational upper bound (Rayleigh–Ritz)**: let `T` be a continuous linear
operator on a real inner product space and `S` a nontrivial subspace. Then the
infimum of the Rayleigh quotient over the full space is at most its infimum over
`S`:
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
In the full-CI setting the left side is the full-CI ground-state energy and the right
side is the variational energy obtained by diagonalizing the selected subspace, so the
latter is an upper bound for the former. -/
theorem variational_selected_subspace_ge_ground
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (S : Submodule ℝ E) [Nontrivial E] [Nontrivial S] :
    (⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient (x : E))
      ≤ (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E)) :=
  Internal.variational_selected_subspace_ge_ground T S

/-- 【中文】**扩大空间的单调性**：若参考空间 `R` 包含于扩大空间 `S`，则
$E_S\le E_R$；加入被接受的行列式只会降低（或保持）变分能量。
[English] **Monotonicity under enlargement**: if the reference space `R` is contained
in the enlarged space `S`, then $E_S\le E_R$; adding accepted determinants can only
lower (or preserve) the variational energy. -/
theorem variational_enlargement_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (R S : Submodule ℝ E) (hRS : R ≤ S)
    [Nontrivial R] [Nontrivial S] :
    (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E))
      ≤ (⨅ x : {x : R // x ≠ 0}, T.rayleighQuotient ((x : R) : E)) :=
  Internal.variational_enlargement_le T R S hRS

/-- 【中文】**有限维基态本征值**：在有限维实内积空间中，对称 Hamiltonian 的
Rayleigh 商下确界确为本征值，即基态能量。
[English] **Finite-dimensional ground-state eigenvalue**: in a finite-dimensional real
inner product space, the infimum of the Rayleigh quotient of a symmetric Hamiltonian is
indeed an eigenvalue, i.e. the ground-state energy. -/
theorem variational_ground_is_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      (⨅ x : {x : E // x ≠ 0},
        (inner ℝ (T (x : E)) (x : E) / ‖(x : E)‖ ^ 2 : ℝ)) :=
  Internal.variational_ground_is_eigenvalue T hT

/-- 【中文】**参考子空间的包含关系**：参考子空间包含于带选择准则的扩大子空间。
[English] **Inclusion of the reference subspace**: the reference subspace is contained
in the selection-rule enlarged subspace. -/
theorem referenceSubspace_le_selectedSubspace
    (M : FullCIModel Ref Ext) (θ : ℝ) :
    M.referenceSubspace ≤ M.selectedSubspace θ :=
  Internal.referenceSubspace_le_selectedSubspace M θ

/-- 【中文】**反例：二阶估计不是严格误差界**。存在一个模型，其外部二阶估计为
$+4/3$，而精确全 CI 基态能量为 $-4$。因此 $E_0+E_{\mathrm{PT2}}$ 不是全 CI 能量的
严格下界，也不能作为有保证的误差证书。
[English] **Counterexample: the second-order estimate is not a strict error bound.**
There exists a model whose external second-order estimate is $+4/3$ while the exact
full-CI ground-state energy is $-4$. Hence $E_0+E_{\mathrm{PT2}}$ is not a strict lower
bound for the full-CI energy and cannot serve as a guaranteed error certificate. -/
theorem ePT2_not_a_bound :
    ∃ (M : FullCIModel Unit Unit) (E_gs : ℝ),
      IsGroundEnergy (FullCIModel.quadForm M) FullCIModel.dot E_gs ∧
      FullCIModel.ePT2 M = 4 / 3 ∧ E_gs = -4 ∧ E_gs < FullCIModel.ePT2 M :=
  Internal.ePT2_not_a_bound

/-- 【中文】**反例：二阶估计省略外部–外部耦合**。存在两个外部–外部耦合不同、但
参考数据完全相同的模型，它们的 $E_{\mathrm{PT2}}$ 相同（$-2$），精确基态能量却不同
（$-1$ 与 $-3/2$）。这形式化了“二阶估计省略了所选外部行列式之间的耦合”。
[English] **Counterexample: the second-order estimate omits external–external
coupling.** There exist two models with different external–external couplings but
identical reference data whose $E_{\mathrm{PT2}}$ values coincide ($-2$) while their
exact ground-state energies differ ($-1$ and $-3/2$). This formalizes the statement
that the second-order estimate omits the couplings among selected external
determinants. -/
theorem ePT2_omits_external_coupling :
    ∃ (MA MB : FullCIModel Unit (Fin 2)) (EA EB : ℝ),
      FullCIModel.ePT2 MA = FullCIModel.ePT2 MB ∧
      IsGroundEnergy (FullCIModel.quadForm MA) FullCIModel.dot EA ∧
      IsGroundEnergy (FullCIModel.quadForm MB) FullCIModel.dot EB ∧
      EA ≠ EB :=
  Internal.ePT2_omits_external_coupling

/-- 【中文】**具体值检查**：`modelSingle` 的外部二阶估计为 $4/3$。
[English] **Concrete value check**: the external second-order estimate of
`modelSingle` is $4/3$. -/
theorem modelSingle_ePT2 : FullCIModel.ePT2 modelSingle = 4 / 3 :=
  Internal.modelSingle_ePT2

/-- 【中文】**具体值检查**：`modelA` 与 `modelB` 的外部二阶估计均为 $-2$。
[English] **Concrete value check**: the external second-order estimates of `modelA`
and `modelB` are both $-2$. -/
theorem modelA_modelB_ePT2 :
    FullCIModel.ePT2 modelA = -2 ∧ FullCIModel.ePT2 modelB = -2 :=
  ⟨Internal.modelA_ePT2, Internal.modelB_ePT2⟩

/-- 【中文】**具体值检查**：`modelA` 的精确基态能量为 $-1$。
[English] **Concrete value check**: the exact ground-state energy of `modelA` is
$-1$. -/
theorem modelA_ground :
    IsGroundEnergy (FullCIModel.quadForm modelA) FullCIModel.dot (-1) :=
  Internal.modelA_ground

/-- 【中文】**具体值检查**：`modelB` 的精确基态能量为 $-3/2$。
[English] **Concrete value check**: the exact ground-state energy of `modelB` is
$-3/2$. -/
theorem modelB_ground :
    IsGroundEnergy (FullCIModel.quadForm modelB) FullCIModel.dot (-3 / 2) :=
  Internal.modelB_ground

/-- 【中文】**具体值检查**：`modelSingle` 的精确基态能量为 $-4$。
[English] **Concrete value check**: the exact ground-state energy of `modelSingle` is
$-4$. -/
theorem modelSingle_ground :
    IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot (-4) :=
  Internal.modelSingle_ground


/-- 【中文】**非平凡性检查（主定理）**：`modelSingle` 在阈值 $2$ 下确有被拒绝的连通
外部行列式，因此 `rejected_residual_abs_sum_le` 不是空陈述。
[English] **Nontriviality check (main theorem)**: at threshold $2$, `modelSingle`
indeed has a rejected connected external determinant, so
`rejected_residual_abs_sum_le` is not vacuous. -/
theorem modelSingle_rejected_nonempty :
    (modelSingle.toEN.rejectedConnDet 2).Nonempty :=
  Internal.modelSingle_rejected_nonempty

/-- 【中文】**非平凡性检查（主定理的数值）**：`modelSingle` 在阈值 $2$ 下被拒绝部分的
二阶贡献之和为 $4/3$，而主定理的界为 $2\cdot1=2$。
[English] **Nontriviality check (numerical value of the main theorem)**: at
threshold $2$, the total second-order contribution of the rejected part of
`modelSingle` is $4/3$, while the main theorem's bound is $2\cdot1=2$. -/
theorem modelSingle_rejected_sum :
    (∑ I ∈ modelSingle.toEN.rejectedConnDet 2, modelSingle.toEN.deltaE2 I) = 4 / 3 :=
  Internal.modelSingle_rejected_sum

/-- 【中文】**非平凡性检查（变分上界）**：`modelSingle` 的全空间基态能量为 $-4$，
参考子空间的变分能量为 $0$，故变分上界是严格的（$-4<0$），不是恒等式。
[English] **Nontriviality check (variational upper bound)**: for `modelSingle` the
full-space ground-state energy is $-4$ and the reference-subspace variational energy
is $0$, so the variational upper bound is strict ($-4<0$), not an identity. -/
theorem modelSingle_variational_strict :
    ∃ E_full E_ref : ℝ,
      IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot E_full ∧
      IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
        {x | x (Sum.inr ()) = 0} E_ref ∧
      E_full < E_ref :=
  Internal.modelSingle_variational_strict

end SCI
