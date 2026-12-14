/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Examples.lean — 具体模型、精确基态能量与反例 /
  concrete models, exact ground-state energies, and counterexamples

  【中文】本模块给出三个可以完全手算的有限矩阵模型：
  * `modelSingle`：$2\times2$ 矩阵 $\begin{pmatrix}0&2\\2&-3\end{pmatrix}$，二阶估计
    $4/3$，精确基态能量 $-4$；说明二阶估计可能给出与真实相关能相反的符号，因而
    不是严格的误差界；
  * `modelA` / `modelB`：两个 $3\times3$ 模型共享全部参考数据（$E_P=0$、$H_{II}=1$、
    耦合 $1$），因而 $E_{\mathrm{PT2}}=-2$ 完全相同；但外部–外部耦合分别为 $0$ 与
    $5/2$，精确基态能量分别为 $-1$ 与 $-3/2$。这说明 $E_{\mathrm{PT2}}$ 省略了外部
    行列式之间的耦合，不能单独决定全 CI 基态能量。
  精确基态能量通过平方和（SOS）证书证明：例如 `modelSingle` 的全 CI 二次型满足
  $Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2\ge0$，且在
  $(1,-2)$ 取等。

  【English】This module gives three finite-matrix models that can be computed by hand:
  * `modelSingle`: the $2\times2$ matrix $\begin{pmatrix}0&2\\2&-3\end{pmatrix}$,
    second-order estimate $4/3$, exact ground-state energy $-4$; the estimate can have
    the opposite sign to the true correlation energy and hence is not a strict error
    bound;
  * `modelA` / `modelB`: two $3\times3$ models sharing all reference data
    ($E_P=0$, $H_{II}=1$, coupling $1$), hence the same
    $E_{\mathrm{PT2}}=-2$; but the external–external couplings are $0$ and $5/2$, and
    the exact ground-state energies are $-1$ and $-3/2$. Thus
    $E_{\mathrm{PT2}}$ omits the couplings among external determinants and cannot by
    itself determine the full-CI ground-state energy.
  The exact ground-state energies are certified by sum-of-squares (SOS) identities:
  for example the full-CI quadratic form of `modelSingle` satisfies
  $Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2\ge0$, with equality at
  $(1,-2)$.
-/
import Definitions

open scoped BigOperators
open Classical

namespace SCI
namespace Internal

/-! ### 坐标展开 / Coordinate expansions -/

theorem dot_unit_unit (x : Unit ⊕ Unit → ℝ) :
    FullCIModel.dot x = x (Sum.inl ()) ^ 2 + x (Sum.inr ()) ^ 2 := by
  simp [FullCIModel.dot, Fintype.sum_sum_type, Finset.univ_unique]

theorem quadForm_modelSingle (x : Unit ⊕ Unit → ℝ) :
    FullCIModel.quadForm modelSingle x =
      -3 * x (Sum.inr ()) ^ 2 + 4 * x (Sum.inl ()) * x (Sum.inr ()) := by
  simp [FullCIModel.quadForm, modelSingle, Finset.univ_unique]
  ring

theorem dot_unit_fin2 (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.dot x =
      x (Sum.inl ()) ^ 2 + x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 := by
  simp [FullCIModel.dot, Fintype.sum_sum_type, Finset.univ_unique, Fin.sum_univ_two]
  ring

theorem quadForm_modelA (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.quadForm modelA x =
      x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2
        + 2 * x (Sum.inl ()) * x (Sum.inr 0)
        + 2 * x (Sum.inl ()) * x (Sum.inr 1) := by
  simp [FullCIModel.quadForm, modelA, Finset.univ_unique, Fin.sum_univ_two]
  ring

theorem quadForm_modelB (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.quadForm modelB x =
      x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2
        + 2 * x (Sum.inl ()) * x (Sum.inr 0)
        + 2 * x (Sum.inl ()) * x (Sum.inr 1)
        + 5 * x (Sum.inr 0) * x (Sum.inr 1) := by
  simp [FullCIModel.quadForm, modelB, Finset.univ_unique, Fin.sum_univ_two]
  ring

/-! ### 二阶估计的具体值 / Concrete values of the second-order estimate -/

theorem modelSingle_connectedDet : modelSingle.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelSingle]⟩

theorem modelA_connectedDet : modelA.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelA]⟩

theorem modelB_connectedDet : modelB.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelB]⟩

theorem modelA_deltaE2 (I : Fin 2) : modelA.toEN.deltaE2 I = -1 := by
  simp [FullCIModel.toEN, EpsteinNesbetModel.deltaE2, modelA]

theorem modelB_deltaE2 (I : Fin 2) : modelB.toEN.deltaE2 I = -1 := by
  simp [FullCIModel.toEN, EpsteinNesbetModel.deltaE2, modelB]

theorem modelSingle_ePT2 : FullCIModel.ePT2 modelSingle = 4 / 3 := by
  change modelSingle.toEN.ePT2 = 4 / 3
  simp [FullCIModel.toEN, EpsteinNesbetModel.ePT2, EpsteinNesbetModel.connectedDet,
    EpsteinNesbetModel.connected, EpsteinNesbetModel.deltaE2, modelSingle]
  norm_num

theorem modelA_ePT2 : FullCIModel.ePT2 modelA = -2 := by
  unfold FullCIModel.ePT2
  rw [EpsteinNesbetModel.ePT2, modelA_connectedDet, Fin.sum_univ_two]
  rw [modelA_deltaE2 0, modelA_deltaE2 1]
  norm_num

theorem modelB_ePT2 : FullCIModel.ePT2 modelB = -2 := by
  unfold FullCIModel.ePT2
  rw [EpsteinNesbetModel.ePT2, modelB_connectedDet, Fin.sum_univ_two]
  rw [modelB_deltaE2 0, modelB_deltaE2 1]
  norm_num

/-! ### 精确基态能量 / Exact ground-state energies -/

theorem vecSingle_ne_zero : vecSingle ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inl ())
  norm_num [vecSingle] at h1

theorem vecA_ne_zero : vecA ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inl ())
  norm_num [vecA] at h1

theorem vecB_ne_zero : vecB ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inr 0)
  norm_num [vecB] at h1

/-- 【中文】`modelSingle` 的精确基态能量为 $-4$。证明使用平方和恒等式
$Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2$，并在 $(1,-2)$ 取等。
[English] The exact ground-state energy of `modelSingle` is $-4$. The proof uses the
sum-of-squares identity
$Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2$, with equality at $(1,-2)$. -/
theorem modelSingle_ground :
    IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot (-4) := by
  constructor
  · intro x _
    rw [quadForm_modelSingle, dot_unit_unit]
    nlinarith [sq_nonneg (2 * x (Sum.inl ()) + x (Sum.inr ()))]
  · refine ⟨vecSingle, vecSingle_ne_zero, ?_⟩
    simp [quadForm_modelSingle, dot_unit_unit, vecSingle]
    norm_num

/-- 【中文】`modelA` 的精确基态能量为 $-1$。证明使用平方和恒等式
$Q(x)+\|x\|^2=(x_{\mathrm{ref}}+x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2
 +(x_{\mathrm{ext},1}-x_{\mathrm{ext},2})^2$，并在 $(-2,1,1)$ 取等。
[English] The exact ground-state energy of `modelA` is $-1$. The proof uses the
sum-of-squares identity
$Q(x)+\|x\|^2=(x_{\mathrm{ref}}+x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2
 +(x_{\mathrm{ext},1}-x_{\mathrm{ext},2})^2$, with equality at $(-2,1,1)$. -/
theorem modelA_ground :
    IsGroundEnergy (FullCIModel.quadForm modelA) FullCIModel.dot (-1) := by
  constructor
  · intro x _
    rw [quadForm_modelA, dot_unit_fin2]
    nlinarith [sq_nonneg (x (Sum.inl ()) + x (Sum.inr 0) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inr 0) - x (Sum.inr 1))]
  · refine ⟨vecA, vecA_ne_zero, ?_⟩
    simp [quadForm_modelA, dot_unit_fin2, vecA]
    norm_num

/-- 【中文】`modelB` 的精确基态能量为 $-3/2$。证明使用平方和恒等式
$$Q(x)+\tfrac32\|x\|^2
  =\tfrac32\left(x_{\mathrm{ref}}+\tfrac23(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})\right)^2
   +\tfrac{11}{6}(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2,$$
并在 $(0,1,-1)$ 取等。
[English] The exact ground-state energy of `modelB` is $-3/2$. The proof uses the
sum-of-squares identity
$$Q(x)+\tfrac32\|x\|^2
  =\tfrac32\left(x_{\mathrm{ref}}+\tfrac23(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})\right)^2
   +\tfrac{11}{6}(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2,$$
with equality at $(0,1,-1)$. -/
theorem modelB_ground :
    IsGroundEnergy (FullCIModel.quadForm modelB) FullCIModel.dot (-3 / 2) := by
  constructor
  · intro x _
    rw [quadForm_modelB, dot_unit_fin2]
    nlinarith [sq_nonneg (x (Sum.inl ()) + (2 / 3) * (x (Sum.inr 0) + x (Sum.inr 1))),
      sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1))]
  · refine ⟨vecB, vecB_ne_zero, ?_⟩
    simp [quadForm_modelB, dot_unit_fin2, vecB]
    norm_num

/-! ### 反例：二阶估计不是严格误差界 / Counterexamples: PT2 is not a strict error bound -/

/-- 【中文】存在一个模型，其外部二阶估计为 $+4/3$，而精确全 CI 基态能量为 $-4$。
因此 $E_0+E_{\mathrm{PT2}}$ 不是全 CI 能量的严格下界，也不能作为有保证的误差证书。
[English] There exists a model whose external second-order estimate is $+4/3$ while the
exact full-CI ground-state energy is $-4$. Hence $E_0+E_{\mathrm{PT2}}$ is not a strict
lower bound for the full-CI energy and cannot serve as a guaranteed error
certificate. -/
theorem ePT2_not_a_bound :
    ∃ (M : FullCIModel Unit Unit) (E_gs : ℝ),
      IsGroundEnergy (FullCIModel.quadForm M) FullCIModel.dot E_gs ∧
      FullCIModel.ePT2 M = 4 / 3 ∧ E_gs = -4 ∧ E_gs < FullCIModel.ePT2 M := by
  refine ⟨modelSingle, -4, modelSingle_ground, modelSingle_ePT2, rfl, ?_⟩
  rw [modelSingle_ePT2]
  norm_num

/-- 【中文】存在两个外部–外部耦合不同、但参考数据完全相同的模型，它们的
$E_{\mathrm{PT2}}$ 相同（$-2$），精确基态能量却不同（$-1$ 与 $-3/2$）。这形式化了
“二阶估计省略了所选外部行列式之间的耦合”。
[English] There exist two models with different external–external couplings but
identical reference data whose $E_{\mathrm{PT2}}$ values coincide ($-2$) while their
exact ground-state energies differ ($-1$ and $-3/2$). This formalizes the statement
that the second-order estimate omits the couplings among selected external
determinants. -/
theorem ePT2_omits_external_coupling :
    ∃ (MA MB : FullCIModel Unit (Fin 2)) (EA EB : ℝ),
      FullCIModel.ePT2 MA = FullCIModel.ePT2 MB ∧
      IsGroundEnergy (FullCIModel.quadForm MA) FullCIModel.dot EA ∧
      IsGroundEnergy (FullCIModel.quadForm MB) FullCIModel.dot EB ∧
      EA ≠ EB := by
  refine ⟨modelA, modelB, -1, -3 / 2, ?_, modelA_ground, modelB_ground, ?_⟩
  · rw [modelA_ePT2, modelB_ePT2]
  · norm_num

end Internal
end SCI

namespace SCI
namespace Internal

/-- 【中文】`modelSingle` 在阈值 $2$ 下确实有被拒绝的连通外部行列式（其
$|\Delta E^{(2)}|=4/3\le2$），因此主定理 `rejected_residual_abs_sum_le` 不是空陈述。
[English] At threshold $2$, `modelSingle` indeed has a rejected connected external
determinant (its $|\Delta E^{(2)}|=4/3\le2$), so the main theorem
`rejected_residual_abs_sum_le` is not vacuous. -/
theorem modelSingle_rejected_nonempty :
    (modelSingle.toEN.rejectedConnDet 2).Nonempty := by
  refine ⟨(), ?_⟩
  simp [EpsteinNesbetModel.rejectedConnDet, EpsteinNesbetModel.connectedDet,
    EpsteinNesbetModel.connected, EpsteinNesbetModel.accepts,
    EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
  norm_num

/-- 【中文】`modelSingle` 在阈值 $2$ 下被拒绝部分的二阶贡献之和为 $4/3$，而主定理
给出的界为 $2\cdot1=2$，界成立且非空。
[English] At threshold $2$, the total second-order contribution of the rejected part of
`modelSingle` is $4/3$, while the main theorem's bound is $2\cdot1=2$; the bound holds
and is non-vacuous. -/
theorem modelSingle_rejected_sum :
    (∑ I ∈ modelSingle.toEN.rejectedConnDet 2, modelSingle.toEN.deltaE2 I) = 4 / 3 := by
  rw [EpsteinNesbetModel.rejectedConnDet, modelSingle_connectedDet]
  rw [show (Finset.univ.filter (fun I => ¬ modelSingle.toEN.accepts 2 I)) = Finset.univ from by
    apply Finset.filter_true_of_mem
    intro I _
    simp [EpsteinNesbetModel.accepts, EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
    norm_num]
  simp [EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
  norm_num

/-- 【中文】`modelSingle` 的参考子空间（外部分量为零）的变分能量为 $0$。
[English] The variational energy of the reference subspace (vanishing external
component) of `modelSingle` is $0$. -/
theorem modelSingle_reference_ground :
    IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
      {x | x (Sum.inr ()) = 0} 0 := by
  constructor
  · intro x hx _
    rw [quadForm_modelSingle, hx]
    ring_nf
    simp
  · refine ⟨vecSingleRef, ?_, ?_, ?_⟩
    · simp [vecSingleRef]
    · intro h
      have h1 := congrFun h (Sum.inl ())
      norm_num [vecSingleRef] at h1
    · simp [quadForm_modelSingle, vecSingleRef]

/-- 【中文】`modelSingle` 展示变分上界是严格的：全空间基态能量为 $-4$，参考子空间的
变分能量为 $0$，故 $-4<0$。这验证 `variational_selected_subspace_ge_ground` 的
不等式不是恒等式。
[English] `modelSingle` exhibits a strict variational upper bound: the full-space
ground-state energy is $-4$ while the reference-subspace variational energy is $0$,
so $-4<0$. This verifies that the inequality in
`variational_selected_subspace_ge_ground` is not an identity. -/
theorem modelSingle_variational_strict :
    ∃ E_full E_ref : ℝ,
      IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot E_full ∧
      IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
        {x | x (Sum.inr ()) = 0} E_ref ∧
      E_full < E_ref := by
  exact ⟨-4, 0, modelSingle_ground, modelSingle_reference_ground, by norm_num⟩

end Internal
end SCI
