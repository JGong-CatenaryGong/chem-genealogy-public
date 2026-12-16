/-
ACE — 与共享 kernel 不变性接口的对接。

`ChemLean.Kernel.Symmetry` 提供的 `IsInvariantObservable` 是“在群作用下不变的实值可观测量”
的共享定义：

```
def IsInvariantObservable {G X : Type*} [Group G] [MulAction G X] (f : X → ℝ) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x
```

要让 ACE 的邻居置换不变性直接改写成该接口的实例，需要 `Neighborhood J` 上有一个真正的
`MulAction (Equiv.Perm (Fin J))`。本文件给出该作用 `π • R = R ∘ π⁻¹`（左作用），并证明
两者等价。于是 ACE 的置换不变性不是本地重造的概念，而是共享接口的一个实例。

整体欧氏变换（平移半直积正交变换）在 kernel-1.0.0 中没有 `Group` 实例，因此
`IsEuclidInvariant` 以坐标形式给出；这一点记录在 `report.json` 的 `definition_decisions`。

English summary: the kernel module `ChemLean.Kernel.Symmetry` defines `IsInvariantObservable` for
a group acting on a state space. Installing the left action `π • R = R ∘ π⁻¹` on neighbourhoods
turns ACE permutation invariance into an instance of that shared interface. The full Euclidean
group (translations semidirect orthogonal maps) has no `Group` instance in kernel-1.0.0, so
`IsEuclidInvariant` stays in coordinate form; this is recorded in the report.
-/
import Definitions
import Statements
import ChemLean.Kernel.Symmetry

open scoped BigOperators

namespace ChemLean
namespace ACE

noncomputable section

/-- 邻居置换群在邻域上的左作用：`π • R = R ∘ π⁻¹`。 -/
instance instMulActionPerm (J : ℕ) : MulAction (Equiv.Perm (Fin J)) (Neighborhood J) where
  smul π R := ⟨fun j => R (π.symm j)⟩
  one_smul R := by
    ext j
    rfl
  mul_smul a b R := by
    ext j
    rfl

/-- ACE 的置换不变性就是共享 kernel 接口 `IsInvariantObservable` 的实例。 -/
theorem isPermInvariant_iff_kernel {J : ℕ} (f : Neighborhood J → ℝ) :
    Kernel.IsInvariantObservable (G := Equiv.Perm (Fin J)) (X := Neighborhood J) f
      ↔ IsPermInvariant f := by
  constructor
  · intro h π R
    exact h π.symm R
  · intro h π R
    exact h π.symm R

/-- 主定理第 1 条在 kernel 接口下的表述：对称匹配的体阶 `N` 关联函数是
`ChemLean.Kernel.IsInvariantObservable` 的一个实例。 -/
theorem ace_basis_kernel_form {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ)
    (h : ∀ α j, IsEuclidInvariant (ψ α j)) :
    Kernel.IsInvariantObservable (G := Equiv.Perm (Fin J)) (X := Neighborhood J)
      (symmetrize (nCorrelation ψ)) :=
  (isPermInvariant_iff_kernel _).mpr (ace_basis_invariance ψ h).2

end

end ACE
end ChemLean