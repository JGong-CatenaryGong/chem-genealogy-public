/-
ACE — 原子团簇展开（Atomic Cluster Expansion）形式化词汇表。

本文件给出 TH-000225 所需的最小词汇：

* `Vec3` / `dot`：三维欧氏空间与内积，用 `Fin 3 → ℝ` 表示，线性与拓扑结构全部来自 `Pi`。
* `OrthMap`：保持内积的线性变换（正交变换，含反射）。
* `Neighborhood J`：`J` 个邻居原子的位置，作为专用类型以便承载唯一的邻居置换作用。
* `relVec` / `relDot`：相对坐标及其内积——ACE 描述量的欧氏不变量核心。
* `IsTranslationInvariant` / `IsOrthInvariant` / `IsPermInvariant` / `IsEuclidInvariant`：
  四类不变性谓词；`IsEuclidInvariant` 是平移与正交变换联合作用下的不变性。
* `symmetrize`：对邻居置换群求平均的对称化算子。
* `densityProduct` / `nCorrelation`：体阶为 `N` 的密度投影乘积与 ACE 的 `N` 关联函数。
* `energyExpansion`：`E = ∑ c_B B` 形式的原子能量展开。
* `CompletenessInClosure`：完备性假设（在闭包意义下），只作为显式前提出现。
* `permInvariantSubmodule`：置换不变函数构成的 `ℝ`-子模及其闭性。

English summary: vocabulary for the atomic cluster expansion — Euclidean vectors and their inner
product, orthogonal maps, atomic neighbourhoods, relative-coordinate invariants, the four
invariance predicates, the neighbour-permutation symmetriser, body-ordered density products and
`N`-correlations, the linear ACE energy expansion, and the explicit closure-completeness premise.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ChemLean
namespace ACE

noncomputable section

/-! ## 1. 三维欧氏空间 -/

/-- 三维实向量，用 `Fin 3 → ℝ` 表示。 -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- 欧氏内积 $u \cdot v = \sum_{i=1}^{3} u_i v_i$。 -/
def dot (u v : Vec3) : ℝ := ∑ i : Fin 3, u i * v i

theorem dot_comm (u v : Vec3) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem dot_neg_left (u v : Vec3) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dot_sub_left (u v w : Vec3) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_neg_neg (u v : Vec3) : dot (-u) (-v) = dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul_neg]

theorem dot_self_nonneg (u : Vec3) : 0 ≤ dot u u := by
  simp only [dot]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

/-- 内积的定性：`dot u u = 0` 蕴含 `u = 0`。 -/
theorem eq_zero_of_dot_self_eq_zero {u : Vec3} (h : dot u u = 0) : u = 0 := by
  funext i
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u j * u j :=
    fun j _ => mul_self_nonneg (u j)
  have hle : u i * u i ≤ dot u u := Finset.single_le_sum hnn (Finset.mem_univ i)
  rw [h] at hle
  have hzero : u i * u i = 0 := le_antisymm hle (mul_self_nonneg (u i))
  simpa using mul_self_eq_zero.mp hzero

/-! ## 2. 正交变换 -/

/-- 保持欧氏内积的线性变换（正交变换，包含反射）。 -/
structure OrthMap where
  toFun : Vec3 → Vec3
  map_add' : ∀ u v : Vec3, toFun (u + v) = toFun u + toFun v
  map_smul' : ∀ (c : ℝ) (u : Vec3), toFun (c • u) = c • toFun u
  dot_preserving : ∀ u v : Vec3, dot (toFun u) (toFun v) = dot u v

namespace OrthMap

instance : CoeFun OrthMap (fun _ => Vec3 → Vec3) := ⟨OrthMap.toFun⟩

theorem map_neg (Q : OrthMap) (u : Vec3) : Q (-u) = -Q u := by
  simpa using Q.map_smul' (-1) u

theorem map_sub (Q : OrthMap) (u v : Vec3) : Q (u - v) = Q u - Q v := by
  rw [sub_eq_add_neg, Q.map_add', map_neg, sub_eq_add_neg]

/-- 恒等正交变换。 -/
protected def id : OrthMap where
  toFun := fun u => u
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  dot_preserving := fun _ _ => rfl

end OrthMap

/-! ## 3. 原子邻域与作用 -/

/-- 原子邻域：`J` 个邻居原子的位置。作为专用类型，使邻居置换作用成为该类型上唯一的
`MulAction`，从而不与 `Pi` 上的任何既有实例冲突。 -/
structure Neighborhood (J : ℕ) where
  pos : Fin J → Vec3

namespace Neighborhood

instance {J : ℕ} : CoeFun (Neighborhood J) (fun _ => Fin J → Vec3) :=
  ⟨Neighborhood.pos⟩

@[ext]
theorem ext {J : ℕ} {R S : Neighborhood J} (h : ∀ j, R j = S j) : R = S := by
  obtain ⟨rp⟩ := R
  obtain ⟨sp⟩ := S
  have h' : rp = sp := funext h
  rw [h']

end Neighborhood

/-- 正交变换同时作用在所有邻居位置上。 -/
def orthAct {J : ℕ} (Q : OrthMap) (R : Neighborhood J) : Neighborhood J :=
  ⟨fun j => Q (R j)⟩

/-- 整体平移。 -/
def translateAct {J : ℕ} (t : Vec3) (R : Neighborhood J) : Neighborhood J :=
  ⟨fun j => R j + t⟩

/-- 邻居标号置换（标号重命名）。 -/
def permAct {J : ℕ} (π : Equiv.Perm (Fin J)) (R : Neighborhood J) : Neighborhood J :=
  ⟨fun j => R (π j)⟩

/-- 相对坐标：邻居 `j` 相对邻居 `i` 的位置矢量。 -/
def relVec {J : ℕ} (R : Neighborhood J) (i j : Fin J) : Vec3 := R j - R i

/-- 欧氏不变的成对描述量：两个相对坐标的内积。 -/
noncomputable def relDot {J : ℕ} (R : Neighborhood J) (i j k l : Fin J) : ℝ :=
  dot (relVec R i j) (relVec R k l)

/-! ## 4. 不变性谓词 -/

/-- 整体平移不变。 -/
def IsTranslationInvariant {J : ℕ} (f : Neighborhood J → ℝ) : Prop :=
  ∀ (t : Vec3) (R : Neighborhood J), f (translateAct t R) = f R

/-- 正交变换不变。 -/
def IsOrthInvariant {J : ℕ} (f : Neighborhood J → ℝ) : Prop :=
  ∀ (Q : OrthMap) (R : Neighborhood J), f (orthAct Q R) = f R

/-- 邻居置换不变。 -/
def IsPermInvariant {J : ℕ} (f : Neighborhood J → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin J)) (R : Neighborhood J), f (permAct π R) = f R

/-- 联合欧氏不变：对任意“平移后接正交变换”的整体变换不变。 -/
def IsEuclidInvariant {J : ℕ} (f : Neighborhood J → ℝ) : Prop :=
  ∀ (Q : OrthMap) (t : Vec3) (R : Neighborhood J), f (orthAct Q (translateAct t R)) = f R

/-! ## 5. 相对坐标的描述量不变 -/

theorem relVec_translateAct {J : ℕ} (t : Vec3) (R : Neighborhood J) (i j : Fin J) :
    relVec (translateAct t R) i j = relVec R i j := by
  ext k
  simp only [relVec, translateAct, Pi.sub_apply, Pi.add_apply]
  ring

theorem relVec_orthAct {J : ℕ} (Q : OrthMap) (R : Neighborhood J) (i j : Fin J) :
    relVec (orthAct Q R) i j = Q (relVec R i j) := by
  simp only [relVec, orthAct, OrthMap.map_sub]

theorem relDot_translate_invariant {J : ℕ} (t : Vec3) (R : Neighborhood J)
    (i j k l : Fin J) :
    relDot (translateAct t R) i j k l = relDot R i j k l := by
  simp only [relDot, relVec_translateAct]

theorem relDot_orth_invariant {J : ℕ} (Q : OrthMap) (R : Neighborhood J)
    (i j k l : Fin J) :
    relDot (orthAct Q R) i j k l = relDot R i j k l := by
  simp only [relDot, relVec_orthAct]
  rw [Q.dot_preserving (relVec R i j) (relVec R k l)]

/-- **核心不变量引理**：相对坐标的 Gram 型描述量对“正交变换 + 平移”的整体欧氏变换不变。 -/
theorem relDot_euclid_invariant {J : ℕ} (Q : OrthMap) (t : Vec3) (R : Neighborhood J)
    (i j k l : Fin J) :
    relDot (orthAct Q (translateAct t R)) i j k l = relDot R i j k l := by
  rw [relDot_orth_invariant, relDot_translate_invariant]

theorem relDot_permAct {J : ℕ} (π : Equiv.Perm (Fin J)) (R : Neighborhood J)
    (i j k l : Fin J) :
    relDot (permAct π R) i j k l = relDot R (π i) (π j) (π k) (π l) := by
  simp only [relDot, relVec, permAct]

/-- 由相对内积数据构造的任何通道都是欧氏不变的。 -/
theorem isEuclidInvariant_comp_relDot {J : ℕ}
    (F : (Fin J → Fin J → Fin J → Fin J → ℝ) → ℝ) :
    IsEuclidInvariant (fun R => F (relDot R)) := by
  intro Q t R
  show F (relDot (orthAct Q (translateAct t R))) = F (relDot R)
  rw [show relDot (orthAct Q (translateAct t R)) = relDot R by
    funext i j k l
    exact relDot_euclid_invariant Q t R i j k l]

/-! ## 6. 置换作用与对称化 -/

theorem permAct_permAct {J : ℕ} (π σ : Equiv.Perm (Fin J)) (R : Neighborhood J) :
    permAct π (permAct σ R) = permAct (σ * π) R := by
  ext j
  simp only [permAct, Equiv.Perm.mul_apply]

/-- 对邻居置换群求和的对称化算子。 -/
def symmetrize {J : ℕ} (f : Neighborhood J → ℝ) : Neighborhood J → ℝ :=
  fun R => ∑ π : Equiv.Perm (Fin J), f (permAct π R)

/-- **对称化的不变性**：对称化后的函数对邻居置换不变。 -/
theorem symmetrize_perm_invariant {J : ℕ} (f : Neighborhood J → ℝ) :
    IsPermInvariant (symmetrize f) := by
  intro σ R
  show (∑ π : Equiv.Perm (Fin J), f (permAct π (permAct σ R)))
      = ∑ π : Equiv.Perm (Fin J), f (permAct π R)
  simp only [permAct_permAct]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π => f (permAct π R))

/-- 对称化算子在相差一个群阶因子的意义下幂等。 -/
theorem symmetrize_idem {J : ℕ} (f : Neighborhood J → ℝ) (R : Neighborhood J) :
    symmetrize (symmetrize f) R
      = (Fintype.card (Equiv.Perm (Fin J)) : ℝ) * symmetrize f R := by
  have h : ∀ σ : Equiv.Perm (Fin J), symmetrize f (permAct σ R) = symmetrize f R :=
    fun σ => symmetrize_perm_invariant f σ R
  show (∑ σ : Equiv.Perm (Fin J), symmetrize f (permAct σ R)) = _
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem permAct_orthAct {J : ℕ} (π : Equiv.Perm (Fin J)) (Q : OrthMap)
    (R : Neighborhood J) :
    permAct π (orthAct Q R) = orthAct Q (permAct π R) := by
  ext j
  rfl

theorem permAct_translateAct {J : ℕ} (π : Equiv.Perm (Fin J)) (t : Vec3)
    (R : Neighborhood J) :
    permAct π (translateAct t R) = translateAct t (permAct π R) := by
  ext j
  rfl

/-- **对称化保持欧氏不变性**：邻居置换作用与整体欧氏变换作用可交换，因此对置换群求平均
不破坏整体不变性。这与 `symmetrize_perm_invariant` 合起来说明 ACE 基同时具有两类不变性。 -/
theorem symmetrize_isEuclidInvariant {J : ℕ} (f : Neighborhood J → ℝ)
    (hf : IsEuclidInvariant f) : IsEuclidInvariant (symmetrize f) := by
  intro Q t R
  show (∑ π : Equiv.Perm (Fin J), f (permAct π (orthAct Q (translateAct t R))))
      = ∑ π : Equiv.Perm (Fin J), f (permAct π R)
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [permAct_orthAct, permAct_translateAct]
  exact hf Q t (permAct π R)

/-! ## 7. 体阶、密度投影与关联函数 -/

/-- 体阶为 `N` 的密度投影乘积：沿邻居选择 `sel` 把 `N` 个单粒子通道相乘。 -/
def densityProduct {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (sel : Fin N → Fin J) (R : Neighborhood J) : ℝ :=
  ∏ α : Fin N, ψ α (sel α) R

/-- ACE 的体阶 `N` 关联函数：对所有邻居选择求和。 -/
def nCorrelation {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ) :
    Neighborhood J → ℝ :=
  fun R => ∑ sel : Fin N → Fin J, densityProduct ψ sel R

theorem densityProduct_isEuclidInvariant {J N : ℕ}
    (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j)) (sel : Fin N → Fin J) :
    IsEuclidInvariant (densityProduct ψ sel) := by
  intro Q t R
  exact Finset.prod_congr rfl (fun α _ => h α (sel α) Q t R)

/-- **`N` 关联函数的欧氏不变性**：体阶 `N` 的对称匹配关联函数在整体欧氏变换下不变。 -/
theorem nCorrelation_isEuclidInvariant {J N : ℕ}
    (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j)) :
    IsEuclidInvariant (nCorrelation ψ) := by
  intro Q t R
  exact Finset.sum_congr rfl
    (fun sel _ => densityProduct_isEuclidInvariant ψ h sel Q t R)

/-- 角动量耦合（Clebsch–Gordan 系数）是标量权重，故耦合后仍是上述乘积的标量线性组合，
其欧氏不变性由每一项的不变性继承。 -/
theorem coupledBasis_isEuclidInvariant {J N : ℕ}
    (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j))
    (g : (Fin N → Fin J) → ℝ) :
    IsEuclidInvariant
      (fun R => ∑ sel : Fin N → Fin J, g sel * densityProduct ψ sel R) := by
  intro Q t R
  refine Finset.sum_congr rfl (fun sel _ => ?_)
  rw [densityProduct_isEuclidInvariant ψ h sel Q t R]

/-! ## 8. 能量展开 -/

/-- ACE 原子能量：对称匹配基函数的有限线性组合 $E = \sum_{\mathbf n\mathbf l i} c B$。 -/
def energyExpansion {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ) : Neighborhood J → ℝ :=
  fun R => ∑ i : ι, c i * B i R

theorem energyExpansion_eq_sum_smul {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ) :
    energyExpansion B c = ∑ i : ι, c i • B i := by
  funext R
  simp only [energyExpansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem energyExpansion_sub {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c d : ι → ℝ) :
    energyExpansion B c - energyExpansion B d = energyExpansion B (c - d) := by
  funext R
  simp only [energyExpansion, Pi.sub_apply, Finset.sum_sub_distrib, sub_mul]

theorem energyExpansion_isEuclidInvariant {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ)
    (hB : ∀ i, IsEuclidInvariant (B i)) :
    IsEuclidInvariant (energyExpansion B c) := by
  intro Q t R
  exact Finset.sum_congr rfl (fun i _ => by rw [hB i Q t R])

theorem energyExpansion_isPermInvariant {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ)
    (hB : ∀ i, IsPermInvariant (B i)) :
    IsPermInvariant (energyExpansion B c) := by
  intro π R
  exact Finset.sum_congr rfl (fun i _ => by rw [hB i π R])

/-- **展开系数的唯一性**：基函数线性独立时，同一能量函数的 ACE 系数向量唯一。 -/
theorem energyExpansion_coeff_unique {J : ℕ} {ι : Type*} [Fintype ι]
    {B : ι → Neighborhood J → ℝ} (hB : LinearIndependent ℝ B)
    {c d : ι → ℝ} (h : energyExpansion B c = energyExpansion B d) : c = d := by
  have h0 : energyExpansion B (c - d) = 0 := by
    rw [← energyExpansion_sub, h, sub_self]
  have h1 : ∑ i : ι, (c i - d i) • B i = 0 := by
    rw [← energyExpansion_eq_sum_smul]
    exact h0
  have h2 : ∀ i : ι, c i - d i = 0 :=
    (Fintype.linearIndependent_iff.mp hB) (fun i => c i - d i) h1
  funext i
  exact sub_eq_zero.mp (h2 i)

/-! ## 9. 完备性（闭包意义）与不变子模 -/

/-- ACE 基的完备性假设：所有置换不变函数都落在基函数张成空间在连续函数拓扑下闭包中。

这是 Dusson 等（2022）Theorem 8 的**结论**，本工件把它作为显式前提 `hcomplete`，
不隐藏在任何结构或类型类中；`CompletenessInClosure.dense` 是其投影（解包）。 -/
structure CompletenessInClosure {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) : Prop where
  dense : ∀ p : Neighborhood J → ℝ, IsPermInvariant p →
    p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))

theorem isPermInvariant_zero {J : ℕ} : IsPermInvariant (0 : Neighborhood J → ℝ) := by
  intro π R
  rfl

theorem isPermInvariant_add {J : ℕ} {f g : Neighborhood J → ℝ}
    (hf : IsPermInvariant f) (hg : IsPermInvariant g) : IsPermInvariant (f + g) := by
  intro π R
  simp only [Pi.add_apply, hf π R, hg π R]

theorem isPermInvariant_smul {J : ℕ} (c : ℝ) {f : Neighborhood J → ℝ}
    (hf : IsPermInvariant f) : IsPermInvariant (c • f) := by
  intro π R
  simp only [Pi.smul_apply, hf π R]

/-- 置换不变函数构成 `ℝ`-子模。 -/
def permInvariantSubmodule (J : ℕ) : Submodule ℝ (Neighborhood J → ℝ) where
  carrier := {f | IsPermInvariant f}
  zero_mem' := isPermInvariant_zero
  add_mem' := fun hf hg => isPermInvariant_add hf hg
  smul_mem' := fun c _ hf => isPermInvariant_smul c hf

/-- 置换不变函数集合在 `Neighborhood J → ℝ` 的积拓扑中是闭集。 -/
theorem isClosed_permInvariant (J : ℕ) :
    IsClosed (permInvariantSubmodule J : Set (Neighborhood J → ℝ)) := by
  have hset : (permInvariantSubmodule J : Set (Neighborhood J → ℝ))
      = ⋂ (π : Equiv.Perm (Fin J)), ⋂ (R : Neighborhood J),
          {f : Neighborhood J → ℝ | f (permAct π R) = f R} := by
    ext f
    simp only [Submodule.coe_set_mk, Set.mem_setOf_eq, Set.mem_iInter, IsPermInvariant]
    rfl
  rw [hset]
  refine isClosed_iInter (fun π => isClosed_iInter (fun R => ?_))
  exact isClosed_eq (continuous_apply (permAct π R)) (continuous_apply R)

/-- **闭包保持对称性**：不变基函数张成空间在闭包中仍然只含不变函数。

这把卡片“完备性只在取极限意义下成立”的断言形式化：闭包不会引入破坏对称性的元素。 -/
theorem closure_span_subset_permInvariant {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (hB : ∀ i, IsPermInvariant (B i)) :
    closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))
      ⊆ {f : Neighborhood J → ℝ | IsPermInvariant f} := by
  have hsub : Submodule.span ℝ (Set.range B) ≤ permInvariantSubmodule J := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hB i
  calc closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))
      ⊆ closure (permInvariantSubmodule J : Set (Neighborhood J → ℝ)) :=
        closure_mono (fun f hf => hsub hf)
    _ = (permInvariantSubmodule J : Set (Neighborhood J → ℝ)) :=
        (isClosed_permInvariant J).closure_eq

/-- 完备性前提的解包形式：在完备性假设下，置换不变性恰好等价于落在张成空间的闭包中。 -/
theorem isPermInvariant_iff_mem_closure {J : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (hB : ∀ i, IsPermInvariant (B i))
    (hcomplete : CompletenessInClosure B) :
    ∀ p : Neighborhood J → ℝ,
      IsPermInvariant p ↔
        p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ)) := by
  intro p
  exact ⟨hcomplete.dense p, fun hp => closure_span_subset_permInvariant B hB hp⟩

end

end ACE
end ChemLean