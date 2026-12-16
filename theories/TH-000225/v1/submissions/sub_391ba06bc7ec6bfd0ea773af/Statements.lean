/-
ACE — 主陈述（TH-000225）。

本文件给出理论卡片七条断言的 Lean 形式化：

* `S1 relDot_gram_invariant` — 相对坐标的 Gram 型描述量在整体欧氏变换（正交变换 + 平移）下不变。
* `S2 twoBody_euclid_invariant` — 体阶 2 的标量不变量 $|\mathbf r_i-\mathbf r_j|^2$ 是欧氏不变量；
  `twoBody_perm_covariant` 给出它在邻居置换下的协变律。
* `S3 ace_basis_invariance` — 对称化后的体阶 `N` 关联函数同时是欧氏不变与置换不变的。
* `S4 ace_energy_invariance` — ACE 能量展开 $E=\sum c_B B$ 继承两类不变性。
* `S5 ace_energy_coeff_unique` — 基函数线性独立时能量展开系数唯一。
* `S6 ace_completeness_closure` — 完备性前提（闭包意义）下，置换不变性恰好等价于落在张成空间闭包中。
* `S7 ace_main_theorem` — 以上断言的合取，作为本工件的主定理。

English summary: the seven formalised assertions of the Theory Card — Euclidean invariance of the
relative-coordinate Gram descriptor, the body-order-2 scalar invariant and its permutation
covariance, simultaneous Euclidean and permutation invariance of the symmetrised body-ordered
`N`-correlation, inheritance of both invariances by the ACE energy expansion, uniqueness of the
expansion coefficients under linear independence, and the closure-completeness characterisation of
permutation-invariant functions. `ace_main_theorem` conjoins them.
-/
import Definitions

open scoped BigOperators

namespace ChemLean
namespace ACE

noncomputable section

/-! ### S1: 相对坐标描述量的欧氏不变性 -/

/-- 相对坐标 Gram 型描述量 $\mathbf r^{j}_{i}\cdot\mathbf r^{l}_{k}$ 对整体欧氏变换不变。 -/
theorem relDot_gram_invariant {J : ℕ} (Q : OrthMap) (t : Vec3) (R : Neighborhood J)
    (i j k l : Fin J) :
    relDot (orthAct Q (translateAct t R)) i j k l = relDot R i j k l :=
  relDot_euclid_invariant Q t R i j k l

/-! ### S2: 体阶 2 的不变量 -/

/-- 两体标量不变量 $|\mathbf r_i - \mathbf r_j|^2$ 是欧氏不变量。 -/
theorem twoBody_euclid_invariant {J : ℕ} (i j : Fin J) :
    IsEuclidInvariant (fun R : Neighborhood J => relDot R i j i j) :=
  isEuclidInvariant_comp_relDot (fun G => G i j i j)

/-- 两体不变量在邻居标号置换下按标号协变。 -/
theorem twoBody_perm_covariant {J : ℕ} (π : Equiv.Perm (Fin J)) (R : Neighborhood J)
    (i j : Fin J) :
    relDot (permAct π R) i j i j = relDot R (π i) (π j) (π i) (π j) :=
  relDot_permAct π R i j i j

/-- 两体不变量为零当且仅当两个邻居重合。 -/
theorem relDot_self_eq_zero_iff {J : ℕ} (R : Neighborhood J) (i j : Fin J) :
    relDot R i j i j = 0 ↔ relVec R i j = 0 := by
  constructor
  · intro h
    exact eq_zero_of_dot_self_eq_zero h
  · intro h
    simp [relDot, h, dot]

/-! ### S3: 对称匹配关联函数的双重不变性 -/

/-- **ACE 基的双重不变性**：对任意欧氏不变的单粒子通道族，体阶 `N` 的对称匹配关联函数
在整体欧氏变换与邻居置换下都不变。 -/
theorem ace_basis_invariance {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j)) :
    IsEuclidInvariant (symmetrize (nCorrelation ψ)) ∧
      IsPermInvariant (symmetrize (nCorrelation ψ)) :=
  ⟨symmetrize_isEuclidInvariant _ (nCorrelation_isEuclidInvariant ψ h),
    symmetrize_perm_invariant _⟩

/-- 角动量耦合后的标量不变量仍是欧氏不变的。 -/
theorem coupled_basis_invariance {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j)) (g : (Fin N → Fin J) → ℝ) :
    IsEuclidInvariant
      (fun R => ∑ sel : Fin N → Fin J, g sel * densityProduct ψ sel R) :=
  coupledBasis_isEuclidInvariant ψ h g

/-! ### S4: 能量展开的不变性 -/

/-- ACE 能量 $E=\sum_B c_B B$ 继承基函数的两类不变性。 -/
theorem ace_energy_invariance {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ)
    (hE : ∀ i, IsEuclidInvariant (B i)) (hP : ∀ i, IsPermInvariant (B i)) :
    IsEuclidInvariant (energyExpansion B c) ∧ IsPermInvariant (energyExpansion B c) :=
  ⟨energyExpansion_isEuclidInvariant B c hE, energyExpansion_isPermInvariant B c hP⟩

/-! ### S5: 展开系数的唯一性 -/

/-- 基函数线性独立时，给出同一能量函数的 ACE 系数向量唯一。 -/
theorem ace_energy_coeff_unique {J : ℕ} {ι : Type*} [Fintype ι]
    {B : ι → Neighborhood J → ℝ} (hind : LinearIndependent ℝ B) {c d : ι → ℝ}
    (h : energyExpansion B c = energyExpansion B d) : c = d :=
  energyExpansion_coeff_unique hind h

/-! ### S6: 完备性的闭包刻画 -/

/-- 在完备性前提（闭包意义）下，置换不变性与“落在对称匹配基张成空间的闭包中”等价。 -/
theorem ace_completeness_closure {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (hB : ∀ i, IsPermInvariant (B i))
    (hcomplete : CompletenessInClosure B) (p : Neighborhood J → ℝ) :
    IsPermInvariant p ↔
      p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ)) :=
  isPermInvariant_iff_mem_closure B hB hcomplete p

/-- 闭包中不会出现破坏置换对称性的元素（完备性只可能“多出”极限点，不会“多出”对称性）。 -/
theorem ace_closure_keeps_symmetry {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (hB : ∀ i, IsPermInvariant (B i)) :
    closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))
      ⊆ {f : Neighborhood J → ℝ | IsPermInvariant f} :=
  closure_span_subset_permInvariant B hB

/-! ### S7: 主定理 -/

/-- **主定理**。给定对称匹配基 `B`（欧氏不变 + 置换不变 + 线性独立）与闭包意义的完备性前提：

1. 任意系数向量的 ACE 能量展开同时是欧氏不变与置换不变的；
2. 展开系数向量由能量函数唯一确定；
3. 置换不变函数恰好是对称匹配基张成空间的闭包元素。

第 3 条把卡片“按体阶排列的对称多项式在适当函数空间闭包中构成完备基”的断言与“闭包保持对称性”
合并为一个充要刻画。 -/
theorem ace_main_theorem {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ)
    (hE : ∀ i, IsEuclidInvariant (B i)) (hP : ∀ i, IsPermInvariant (B i))
    (hind : LinearIndependent ℝ B) (hcomplete : CompletenessInClosure B) :
    (∀ c : ι → ℝ,
        IsEuclidInvariant (energyExpansion B c) ∧
          IsPermInvariant (energyExpansion B c))
      ∧ (∀ c d : ι → ℝ, energyExpansion B c = energyExpansion B d → c = d)
      ∧ (∀ p : Neighborhood J → ℝ,
          IsPermInvariant p ↔
            p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))) :=
  ⟨fun c => ace_energy_invariance B c hE hP,
    fun c d h => ace_energy_coeff_unique hind h,
    fun p => ace_completeness_closure B hP hcomplete p⟩

end

end ACE
end ChemLean