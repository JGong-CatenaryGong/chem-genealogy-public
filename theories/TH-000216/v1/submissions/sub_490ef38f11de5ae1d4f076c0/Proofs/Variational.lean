/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Variational.lean — 变分上界与 Rayleigh 商基态 /
  variational upper bound and the Rayleigh-quotient ground state

  【中文】本模块把卡片中“所选子空间的变分能量仍是全 CI 基态能量的上界”形式化为
  有限维内积空间上的 Rayleigh 商定理：
  * `variational_selected_subspace_ge_ground`：全空间 Rayleigh 商的下确界不超过任意
    非平凡子空间 Rayleigh 商的下确界，即子空间变分能量 $E_{\mathrm{sel}}$ 满足
    $E_{\mathrm{FCI}}\le E_{\mathrm{sel}}$；
  * `variational_enlargement_le`：若参考空间 $R$ 包含于扩大空间 $S$，则
    $E_S\le E_R$，即加入被接受的行列式只会降低（或保持）变分能量；
  * `variational_ground_is_eigenvalue`：在有限维情形，Rayleigh 商的下确界确为
    Hamiltonian 的本征值（基态能量），从而“对角化扩大空间”得到的就是该变分能量；
  * `referenceSubspace_le_selectedSubspace`：参考子空间包含于带选择准则的扩大子空间。

  【English】This module formalizes the card's statement that “the variational energy
  of the selected subspace remains an upper bound to the ground-state full-CI energy”
  as Rayleigh-quotient theorems on a finite-dimensional inner product space:
  * `variational_selected_subspace_ge_ground`: the infimum of the Rayleigh quotient on
    the full space is at most its infimum on any nontrivial subspace, i.e. the subspace
    variational energy $E_{\mathrm{sel}}$ satisfies
    $E_{\mathrm{FCI}}\le E_{\mathrm{sel}}$;
  * `variational_enlargement_le`: if the reference space $R$ is contained in the
    enlarged space $S$, then $E_S\le E_R$, i.e. adding accepted determinants can only
    lower (or preserve) the variational energy;
  * `variational_ground_is_eigenvalue`: in finite dimension the infimum of the Rayleigh
    quotient is indeed an eigenvalue of the Hamiltonian (the ground-state energy), so
    “diagonalizing the enlarged space” produces exactly this variational energy;
  * `referenceSubspace_le_selectedSubspace`: the reference subspace is contained in the
    selection-rule enlarged subspace.
-/
import Definitions

open scoped BigOperators
open Classical

set_option linter.style.haveILetI false

namespace SCI
namespace Internal

/-- 【中文】内积空间中非零向量子类型的非空性（由 `Nontrivial` 得到）。
[English] Nonemptiness of the subtype of nonzero vectors in an inner product space
(from `Nontrivial`). -/
theorem nonempty_nonzero_subtype {E : Type*} [Zero E] [Nontrivial E] :
    Nonempty {x : E // x ≠ 0} := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  by_cases hx : x = 0
  · exact ⟨⟨y, by simpa [hx] using hxy.symm⟩⟩
  · exact ⟨⟨x, hx⟩⟩

/-- 【中文】子模的非零向量子类型非空性（由 `Nontrivial` 得到）。
[English] Nonemptiness of the subtype of nonzero vectors of a submodule (from
`Nontrivial`). -/
theorem nonempty_nonzero_submodule {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Submodule ℝ E) [Nontrivial S] : Nonempty {x : S // x ≠ 0} := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  by_cases hx : x = 0
  · exact ⟨⟨y, by simpa [hx] using hxy.symm⟩⟩
  · exact ⟨⟨x, hx⟩⟩

/-- 【中文】变分上界（主定理）：设 `T` 是实内积空间上的连续线性算子，`S` 是非平凡
子空间。则全空间 Rayleigh 商的下确界不超过 `S` 上 Rayleigh 商的下确界：
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
在全 CI 语境中，左边是全 CI 基态能量，右边是所选子空间对角化得到的变分能量。

[English] Variational upper bound (main theorem): let `T` be a continuous linear
operator on a real inner product space and `S` a nontrivial subspace. Then the
infimum of the Rayleigh quotient over the full space is at most its infimum over
`S`:
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
In the full-CI setting the left side is the full-CI ground-state energy and the right
side is the variational energy obtained by diagonalizing the selected subspace. -/
theorem variational_selected_subspace_ge_ground
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (S : Submodule ℝ E) [Nontrivial E] [Nontrivial S] :
    (⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient (x : E))
      ≤ (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E)) := by
  haveI : Nonempty {x : E // x ≠ 0} := nonempty_nonzero_subtype
  haveI : Nonempty {x : S // x ≠ 0} := nonempty_nonzero_submodule S
  have hbdd : BddBelow
      (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient (x : E)) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm (x : E))
  apply le_ciInf
  intro s
  exact ciInf_le hbdd ⟨(s.1 : E), by simpa using s.2⟩

/-- 【中文】扩大变分空间只会降低变分能量：若 `R ≤ S`（参考空间包含于扩大空间），
则 $E_S\le E_R$。
[English] Enlarging the variational space can only lower the variational energy: if
`R ≤ S` (the reference space is contained in the enlarged space), then
$E_S\le E_R$. -/
theorem variational_enlargement_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (R S : Submodule ℝ E) (hRS : R ≤ S)
    [Nontrivial R] [Nontrivial S] :
    (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E))
      ≤ (⨅ x : {x : R // x ≠ 0}, T.rayleighQuotient ((x : R) : E)) := by
  haveI : Nonempty {x : S // x ≠ 0} := nonempty_nonzero_submodule S
  haveI : Nonempty {x : R // x ≠ 0} := nonempty_nonzero_submodule R
  have hbdd : BddBelow
      (Set.range fun x : {x : S // x ≠ 0} => T.rayleighQuotient ((x : S) : E)) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm ((x : S) : E))
  apply le_ciInf
  intro r
  have hmem : (r.1 : E) ∈ S := hRS r.1.property
  exact ciInf_le hbdd ⟨(⟨(r.1 : E), hmem⟩ : S), by simpa using r.2⟩

/-- 【中文】有限维情形下，Rayleigh 商的下确界是 Hamiltonian 的本征值，即基态能量。
[English] In finite dimension, the infimum of the Rayleigh quotient is an eigenvalue
of the Hamiltonian, i.e. the ground-state energy. -/
theorem variational_ground_is_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      (⨅ x : {x : E // x ≠ 0},
        (inner ℝ (T (x : E)) (x : E) / ‖(x : E)‖ ^ 2 : ℝ)) := by
  simpa [LinearMap.IsSymmetric, ContinuousLinearMap.coe_coe] using
    (LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional (𝕜 := ℝ) (T := T) hT)

/-- 【中文】参考子空间包含于带选择准则的扩大子空间。
[English] The reference subspace is contained in the selection-rule enlarged
subspace. -/
theorem referenceSubspace_le_selectedSubspace
    {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : FullCIModel Ref Ext) (θ : ℝ) :
    M.referenceSubspace ≤ M.selectedSubspace θ := by
  intro x hx I _
  exact hx I

end Internal
end SCI
