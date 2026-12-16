/-
ACE — 结果组装。

把 `Statements.lean` 中的各条主陈述组装成一个单一的结果记录 `ChemLean.ACE.Result`，
并对其中的每一条给出引用式证明（不做额外的数学工作，只是打包）。
主定理 `ChemLean.ACE.ace_main_theorem` 已在 `Statements.lean` 中给出；本文件额外提供
`Result` 作为关系分析可引用的聚合接口。

English summary: assembles the individual main statements into a single indexed result record
`ChemLean.ACE.Result`, proved by reference to `Statements.lean`. It is the aggregate interface used
by downstream relation analysis; `ace_main_theorem` remains the primary declaration.
-/
import Definitions
import Statements
import Proofs.Witness
import Proofs.KernelBridge

open scoped BigOperators

namespace ChemLean
namespace ACE

noncomputable section

/-- ACE 工件的全部主结论。各字段与 `Statements.lean` 中的定理一一对应。 -/
structure Result : Prop where
  /-- **S1.** 相对坐标 Gram 描述量的整体欧氏不变性。 -/
  gram_invariant : ∀ {J : ℕ} (Q : OrthMap) (t : Vec3) (R : Neighborhood J) (i j k l : Fin J),
    relDot (orthAct Q (translateAct t R)) i j k l = relDot R i j k l
  /-- **S2.** 体阶 2 标量不变量的欧氏不变性与置换协变性。 -/
  two_body : ∀ {J : ℕ} (i j : Fin J),
    IsEuclidInvariant (fun R : Neighborhood J => relDot R i j i j)
  /-- **S3.** 对称匹配的体阶 `N` 关联函数同时欧氏不变与置换不变。 -/
  basis_invariance : ∀ {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ),
    (∀ α j, IsEuclidInvariant (ψ α j)) →
      IsEuclidInvariant (symmetrize (nCorrelation ψ)) ∧
        IsPermInvariant (symmetrize (nCorrelation ψ))
  /-- **S4.** ACE 能量展开继承两类不变性。 -/
  energy_invariance : ∀ {J : ℕ} {ι : Type} [Fintype ι]
    (B : ι → Neighborhood J → ℝ) (c : ι → ℝ),
    (∀ i, IsEuclidInvariant (B i)) → (∀ i, IsPermInvariant (B i)) →
      IsEuclidInvariant (energyExpansion B c) ∧ IsPermInvariant (energyExpansion B c)
  /-- **S5.** 基函数线性独立时展开系数唯一。 -/
  coeff_unique : ∀ {J : ℕ} {ι : Type} [Fintype ι] {B : ι → Neighborhood J → ℝ},
    LinearIndependent ℝ B → ∀ (c d : ι → ℝ),
      energyExpansion B c = energyExpansion B d → c = d
  /-- **S6.** 完备性前提（闭包意义）下置换不变性的充要刻画。 -/
  completeness : ∀ {J : ℕ} {ι : Type} [Fintype ι] (B : ι → Neighborhood J → ℝ),
    (∀ i, IsPermInvariant (B i)) → CompletenessInClosure B → ∀ p : Neighborhood J → ℝ,
      IsPermInvariant p ↔
        p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ))
  /-- **S7.** 主定理：不变性、系数唯一性与闭包完备性的合取。 -/
  main : ∀ {J : ℕ} {ι : Type} [Fintype ι] (B : ι → Neighborhood J → ℝ),
    (∀ i, IsEuclidInvariant (B i)) → (∀ i, IsPermInvariant (B i)) →
      LinearIndependent ℝ B → CompletenessInClosure B →
      (∀ c : ι → ℝ,
          IsEuclidInvariant (energyExpansion B c) ∧ IsPermInvariant (energyExpansion B c))
        ∧ (∀ c d : ι → ℝ, energyExpansion B c = energyExpansion B d → c = d)
        ∧ (∀ p : Neighborhood J → ℝ,
            IsPermInvariant p ↔
              p ∈ closure (Submodule.span ℝ (Set.range B) : Set (Neighborhood J → ℝ)))

/-- 结果记录非空：所有字段都已被证明。 -/
theorem result : Result where
  gram_invariant := fun Q t R i j k l => relDot_gram_invariant Q t R i j k l
  two_body := fun i j => twoBody_euclid_invariant i j
  basis_invariance := fun ψ h => ace_basis_invariance ψ h
  energy_invariance := fun B c hE hP => ace_energy_invariance B c hE hP
  coeff_unique := fun hind c d h => ace_energy_coeff_unique hind h
  completeness := fun B hB hc p => ace_completeness_closure B hB hc p
  main := fun B hE hP hind hc => ace_main_theorem B hE hP hind hc

/-- 对接 kernel 接口后的聚合表述：S3 给出的对称匹配关联函数是
`ChemLean.Kernel.IsInvariantObservable` 的实例。 -/
theorem result_kernel_bridge : ∀ {J N : ℕ} (ψ : Fin N → Fin J → Neighborhood J → ℝ),
    (∀ α j, IsEuclidInvariant (ψ α j)) →
      Kernel.IsInvariantObservable (G := Equiv.Perm (Fin J)) (X := Neighborhood J)
        (symmetrize (nCorrelation ψ)) :=
  fun ψ h => ace_basis_kernel_form ψ h

end

end ACE
end ChemLean