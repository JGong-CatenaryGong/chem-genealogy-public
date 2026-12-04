import Definitions

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Derivation module / 推导模块.

  【中文】本模块证明 Fock 算符 $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$ 的结构性质：
  作用公式、空占据集退化、单轨道加入、只依赖占据轨道、差值恒等式与容斥恒等式。这些定理把理论卡
  给出的算符形式拆解为可机械检查的代数结论，其中「Fock 算符依赖于其自身解」被形式化为差值恒等式
  `HFSCF.HFModel.fockOn_sub` 与一致性定理 `HFSCF.HFModel.fockOn_congr`。

  [English] This module proves structural properties of the Fock operator
  $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$: the action formula, the empty-occupation
  degeneration, insertion of a single orbital, dependence only on the occupied orbitals, the difference
  identity and the inclusion–exclusion identity. These theorems unpack the operator form given by the theory
  card into mechanically checkable algebraic statements; "the operator depends on its own solutions" is
  formalized as the difference identity `HFSCF.HFModel.fockOn_sub` and the congruence theorem
  `HFSCF.HFModel.fockOn_congr`.
-/

namespace HFSCF

section SumApply

/-- 【中文】线性映射的有限和作用在向量上等于逐项作用之和（局部辅助引理）。

[English] A finite sum of linear maps applied to a vector equals the sum of the termwise applications (local
auxiliary lemma). -/
theorem finset_sum_apply {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (s : Finset ι) (F : ι → (χ →ₗ[ℝ] χ)) (x : χ) :
    (∑ j ∈ s, F j) x = ∑ j ∈ s, F j x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, LinearMap.add_apply, ih]

end SumApply

namespace HFModel

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

/-- 【中文】平均场贡献的作用：$(\hat{J}_j-\hat{K}_j)x=\hat{J}_j x-\hat{K}_j x$。

[English] Action of the mean-field contribution: $(\hat{J}_j-\hat{K}_j)x=\hat{J}_j x-\hat{K}_j x$. -/
theorem meanField_apply (M : HFModel χ ι) (φ x : χ) :
    M.meanField φ x = M.J φ x - M.K φ x := rfl

/-- 【中文】Fock 算符的作用公式：$\hat{f}x=\hat{h}x+\sum_{j\in s}(\hat{J}_j x-\hat{K}_j x)$。

[English] Action formula of the Fock operator: $\hat{f}x=\hat{h}x+\sum_{j\in s}(\hat{J}_j x-\hat{K}_j x)$. -/
theorem fockOn_apply (M : HFModel χ ι) (s : Finset ι) (orb : ι → χ) (x : χ) :
    M.fockOn s orb x = M.h x + ∑ j ∈ s, (M.J (orb j) x - M.K (orb j) x) := by
  unfold fockOn
  rw [LinearMap.add_apply, finset_sum_apply]
  rfl

/-- 【中文】理论卡给出的 Fock 方程算符形式：$\hat{f}x=\hat{h}x+\sum_{j\in occ}(\hat{J}_j x-\hat{K}_j x)$，
求和遍及全部占据自旋轨道。

[English] The Fock-operator form given by the theory card:
$\hat{f}x=\hat{h}x+\sum_{j\in occ}(\hat{J}_j x-\hat{K}_j x)$, summed over all occupied spin-orbitals. -/
theorem fock_apply (M : HFModel χ ι) (orb : ι → χ) (x : χ) :
    M.fock orb x = M.h x + ∑ j ∈ M.occ, (M.J (orb j) x - M.K (orb j) x) :=
  M.fockOn_apply M.occ orb x

/-- 【中文】空占据集时 Fock 算符退化为单电子部分，此时不再依赖任何轨道。

[English] For an empty occupied set the Fock operator degenerates to the one-electron part and no longer
depends on any orbital. -/
theorem fockOn_empty (M : HFModel χ ι) (orb : ι → χ) :
    M.fockOn ∅ orb = M.h := by
  unfold fockOn
  simp

/-- 【中文】单个标号上的 Fock 算符：$\hat{h}+(\hat{J}_j-\hat{K}_j)$。

[English] The Fock operator on a single label: $\hat{h}+(\hat{J}_j-\hat{K}_j)$. -/
theorem fockOn_singleton (M : HFModel χ ι) (j : ι) (orb : ι → χ) :
    M.fockOn {j} orb = M.h + M.meanField (orb j) := by
  unfold fockOn
  simp

/-- 【中文】加入一个尚未占据的轨道只增加它的平均场贡献 $\hat{J}_j-\hat{K}_j$。

[English] Adding a not-yet-occupied orbital only adds its mean-field contribution $\hat{J}_j-\hat{K}_j$. -/
theorem fockOn_insert [DecidableEq ι] (M : HFModel χ ι) {j : ι} {s : Finset ι} (hj : j ∉ s)
    (orb : ι → χ) :
    M.fockOn (insert j s) orb = M.fockOn s orb + M.meanField (orb j) := by
  unfold fockOn
  rw [Finset.sum_insert hj]
  abel

/-- 【中文】Fock 算符只依赖于占据轨道：若两组轨道在 `s` 上逐点相同，则对应的 Fock 算符相同。
这是「算符依赖于其自身解」的一致性方向。

[English] The Fock operator depends only on the occupied orbitals: if two orbital assignments agree pointwise
on `s`, the corresponding Fock operators coincide. This is the congruence direction of "the operator depends
on its own solutions". -/
theorem fockOn_congr (M : HFModel χ ι) {s : Finset ι} {orb orb' : ι → χ}
    (h : ∀ j ∈ s, orb' j = orb j) :
    M.fockOn s orb' = M.fockOn s orb := by
  unfold fockOn
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [h j hj])

/-- 【中文】Fock 算符的差值恒等式：两组轨道给出的 Fock 算符之差等于各占据轨道平均场贡献之差的和。
这是理论卡「由于算符依赖于其自身解」这一陈述的精确代数形式。

[English] Difference identity for the Fock operator: the difference of the Fock operators built from two
orbital assignments equals the sum of the differences of the mean-field contributions of the occupied orbitals.
This is the precise algebraic form of the card's statement "because the operator depends on its own solutions". -/
theorem fockOn_sub (M : HFModel χ ι) (s : Finset ι) (orb orb' : ι → χ) :
    M.fockOn s orb' - M.fockOn s orb =
      ∑ j ∈ s, (M.meanField (orb' j) - M.meanField (orb j)) := by
  unfold fockOn
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]

/-- 【中文】容斥恒等式：两个占据集之并与交的 Fock 算符之和等于各自 Fock 算符之和。

[English] Inclusion–exclusion identity: the sum of the Fock operators of the union and the intersection of two
occupied sets equals the sum of the individual Fock operators. -/
theorem fockOn_union_inter [DecidableEq ι] (M : HFModel χ ι) (s₁ s₂ : Finset ι) (orb : ι → χ) :
    M.fockOn (s₁ ∪ s₂) orb + M.fockOn (s₁ ∩ s₂) orb =
      M.fockOn s₁ orb + M.fockOn s₂ orb := by
  unfold fockOn
  have hsum : (∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) + (∑ j ∈ s₁ ∩ s₂, M.meanField (orb j)) =
      (∑ j ∈ s₁, M.meanField (orb j)) + (∑ j ∈ s₂, M.meanField (orb j)) :=
    Finset.sum_union_inter
  calc (M.h + ∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) + (M.h + ∑ j ∈ s₁ ∩ s₂, M.meanField (orb j))
      = (M.h + M.h) + ((∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) +
          (∑ j ∈ s₁ ∩ s₂, M.meanField (orb j))) := by abel
    _ = (M.h + M.h) + ((∑ j ∈ s₁, M.meanField (orb j)) +
          (∑ j ∈ s₂, M.meanField (orb j))) := by rw [hsum]
    _ = (M.h + ∑ j ∈ s₁, M.meanField (orb j)) + (M.h + ∑ j ∈ s₂, M.meanField (orb j)) := by abel

/-- 【中文】若两组轨道在 `s` 上给出相同的平均场贡献，则 Fock 算符相同（`fockOn_congr` 的算符层版本）。

[English] If two orbital assignments give the same mean-field contributions on `s`, the Fock operators
coincide (the operator-level version of `fockOn_congr`). -/
theorem fockOn_eq_of_meanField_eq (M : HFModel χ ι) {s : Finset ι} {orb orb' : ι → χ}
    (h : ∀ j ∈ s, M.meanField (orb' j) = M.meanField (orb j)) :
    M.fockOn s orb' = M.fockOn s orb := by
  unfold fockOn
  congr 1
  exact Finset.sum_congr rfl (fun j hj => h j hj)

/-- 【中文】若所有占据轨道的平均场贡献都为零，则 Fock 算符就是单电子部分。

[English] If every occupied orbital has vanishing mean-field contribution, the Fock operator is the
one-electron part. -/
theorem fockOn_eq_h_of_meanField_zero (M : HFModel χ ι) {s : Finset ι} {orb : ι → χ}
    (h : ∀ j ∈ s, M.meanField (orb j) = 0) :
    M.fockOn s orb = M.h := by
  unfold fockOn
  have hsum : (∑ j ∈ s, M.meanField (orb j)) = 0 := by
    rw [Finset.sum_eq_zero]
    intro j hj
    exact h j hj
  rw [hsum, add_zero]

/-- 【中文】`fock` 是 `fockOn` 在占据集 `occ` 上的特例（解包定理）。

[English] `fock` is the specialization of `fockOn` to the occupied set `occ` (unpacking theorem). -/
theorem fock_eq_fockOn_occ (M : HFModel χ ι) (orb : ι → χ) :
    M.fock orb = M.fockOn M.occ orb := rfl

end HFModel

end HFSCF
