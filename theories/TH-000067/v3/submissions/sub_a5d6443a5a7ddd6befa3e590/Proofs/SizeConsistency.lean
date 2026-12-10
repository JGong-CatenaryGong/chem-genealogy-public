/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — size consistency / 尺寸一致性（可加性）.

  【中文】本文件证明 MP2 相关能的尺寸一致性（可加性）：若把轨道指标按谓词
  `p` 分成两个互不耦合的片段（即四指标不全在同一片段时反对称化积分
  `⟨ab||ij⟩ = 0`），则总 MP2 二级相关能等于两个片段各自相关能之和。
  证明把三个四重和都改写为四元组乘积集上的单重和，利用
  `Finset.sum_subset` 与 `Finset.sum_union` 做分块。

  【English】This file proves size consistency (additivity) of the MP2
  correlation energy: if the orbital index is split by a predicate `p` into
  two decoupled fragments (the antisymmetrized integral `⟨ab||ij⟩` vanishes
  whenever the four indices are not all in one fragment), then the total MP2
  second-order correlation energy is the sum of the two fragment correlation
  energies. The proof rewrites all three fourfold sums as single sums over
  product sets of quadruples and decomposes them with `Finset.sum_subset`
  and `Finset.sum_union`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.Summation
import Mathlib.Tactic.Tauto

open Finset
open scoped BigOperators

namespace MP2
namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】MP2 二级相关能的片段可加性（尺寸一致性）。设 `p` 是可判定的片段
谓词。若当四个指标不全属于同一片段时 `⟨ab||ij⟩ = 0`，则

`E²(M) = E²(M|_p) + E²(M|_{¬p})`，

其中 `M|_p` 是把占据集与虚集都限制到片段 `p` 的 `fragmentModel`。

[English] Fragment additivity (size consistency) of the MP2 second-order
correlation energy. Let `p` be a decidable fragment predicate. If
`⟨ab||ij⟩ = 0` whenever the four indices are not all in the same fragment,
then

`E²(M) = E²(M|_p) + E²(M|_{¬p})`,

where `M|_p` is the `fragmentModel` that restricts both the occupied and
virtual sets to the fragment `p`. -/
theorem secondOrderEnergy_eq_fragment_add (M : Model ι)
    (p : ι → Prop) [DecidablePred p]
    (hzero : ∀ i j a b : ι,
      ¬ ((p i ∧ p j ∧ p a ∧ p b) ∨ (¬p i ∧ ¬p j ∧ ¬p a ∧ ¬p b)) →
      M.eri a b i j = 0) :
    M.secondOrderEnergy =
      (M.fragmentModel p).secondOrderEnergy +
        (M.fragmentModel (fun x => ¬ p x)).secondOrderEnergy := by
  classical
  set G : ((ι × ι) × (ι × ι)) → ℝ := fun q =>
    (M.eri q.2.1 q.2.2 q.1.1 q.1.2) ^ 2 /
      M.excitationDenominator q.1.1 q.1.2 q.2.1 q.2.2 with hG
  set Q : Finset ((ι × ι) × (ι × ι)) :=
    ((M.occ ×ˢ M.occ) ×ˢ (M.vir ×ˢ M.vir)) with hQ
  set QA : Finset ((ι × ι) × (ι × ι)) :=
    (((M.occ.filter p) ×ˢ (M.occ.filter p)) ×ˢ
      ((M.vir.filter p) ×ˢ (M.vir.filter p))) with hQA
  set QB : Finset ((ι × ι) × (ι × ι)) :=
    (((M.occ.filter (fun x => ¬ p x)) ×ˢ (M.occ.filter (fun x => ¬ p x))) ×ˢ
      ((M.vir.filter (fun x => ¬ p x)) ×ˢ (M.vir.filter (fun x => ¬ p x)))) with hQB
  have hMsum : M.secondOrderEnergy =
      (1 / 4) * (∑ i ∈ M.occ, ∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
        (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) := rfl
  have hAsum : (M.fragmentModel p).secondOrderEnergy =
      (1 / 4) * (∑ i ∈ M.occ.filter p, ∑ j ∈ M.occ.filter p,
        ∑ a ∈ M.vir.filter p, ∑ b ∈ M.vir.filter p,
          (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) := rfl
  have hBsum : (M.fragmentModel (fun x => ¬ p x)).secondOrderEnergy =
      (1 / 4) * (∑ i ∈ M.occ.filter (fun x => ¬ p x),
        ∑ j ∈ M.occ.filter (fun x => ¬ p x),
        ∑ a ∈ M.vir.filter (fun x => ¬ p x),
        ∑ b ∈ M.vir.filter (fun x => ¬ p x),
          (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) := rfl
  have hM : M.secondOrderEnergy = (1 / 4) * ∑ q ∈ Q, G q := by
    rw [hMsum, sum4_eq_sum_product]
  have hA : (M.fragmentModel p).secondOrderEnergy = (1 / 4) * ∑ q ∈ QA, G q := by
    rw [hAsum, sum4_eq_sum_product]
  have hB : (M.fragmentModel (fun x => ¬ p x)).secondOrderEnergy =
      (1 / 4) * ∑ q ∈ QB, G q := by
    rw [hBsum, sum4_eq_sum_product]
  have hsub : QA ∪ QB ⊆ Q := by
    intro q hq
    simp only [QA, QB, Q, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at hq ⊢
    tauto
  have hdisj : Disjoint QA QB := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    simp only [QA, QB, Finset.mem_product, Finset.mem_filter] at hqA hqB
    tauto
  have hzeroG : ∀ q ∈ Q, q ∉ QA ∪ QB → G q = 0 := by
    intro q hq hqnot
    have hmem : q.1.1 ∈ M.occ ∧ q.1.2 ∈ M.occ ∧ q.2.1 ∈ M.vir ∧ q.2.2 ∈ M.vir := by
      simpa [Q, Finset.mem_product, and_assoc] using hq
    have hnA : ¬ (p q.1.1 ∧ p q.1.2 ∧ p q.2.1 ∧ p q.2.2) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hqnot
      simp only [QA, QB, Finset.mem_union, Finset.mem_product, Finset.mem_filter]
      exact Or.inl ⟨⟨⟨hmem.1, h1⟩, ⟨hmem.2.1, h2⟩⟩,
        ⟨⟨hmem.2.2.1, h3⟩, ⟨hmem.2.2.2, h4⟩⟩⟩
    have hnB : ¬ (¬p q.1.1 ∧ ¬p q.1.2 ∧ ¬p q.2.1 ∧ ¬p q.2.2) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hqnot
      simp only [QA, QB, Finset.mem_union, Finset.mem_product, Finset.mem_filter]
      exact Or.inr ⟨⟨⟨hmem.1, h1⟩, ⟨hmem.2.1, h2⟩⟩,
        ⟨⟨hmem.2.2.1, h3⟩, ⟨hmem.2.2.2, h4⟩⟩⟩
    have hz : M.eri q.2.1 q.2.2 q.1.1 q.1.2 = 0 :=
      hzero q.1.1 q.1.2 q.2.1 q.2.2 (by tauto)
    simp [hG, hz]
  have hsum : ∑ q ∈ Q, G q = ∑ q ∈ QA, G q + ∑ q ∈ QB, G q := by
    rw [← Finset.sum_subset hsub hzeroG, Finset.sum_union hdisj]
  rw [hM, hA, hB, hsum]
  ring

end Model
end MP2
