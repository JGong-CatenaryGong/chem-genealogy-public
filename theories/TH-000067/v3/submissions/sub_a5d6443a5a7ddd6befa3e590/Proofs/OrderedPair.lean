/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — ordered-pair form of the MP2 energy / MP2 能量的有序对形式.

  【中文】本文件证明：无序对（四分之一求和）形式的二级相关能与卡片中的
  有序对双激发求和相等。证明分两层使用 `two_mul_sum_lt`：
  1. 固定占据对 `(i,j)`，利用虚指标交换的反对称性（平方后对称）把
     `∑_{a<b}` 的双倍和化为全 `(a,b)` 和；
  2. 再对占据指标使用同一引理，得到 `∑_{i<j}` 的双倍和。
  对角项 `⟨ab||ii⟩`、`⟨aa||ij⟩` 由反对称性为零。

  【English】This file proves that the unordered-pair (quarter-sum) form of
  the second-order correlation energy equals the card's ordered-pair
  double-excitation sum. The proof applies `two_mul_sum_lt` twice:
  1. for fixed occupied pair `(i,j)`, the antisymmetry under exchange of
     virtual indices (symmetric after squaring) turns twice the `∑_{a<b}`
     sum into the full `(a,b)` sum;
  2. applying the same lemma to the occupied indices gives twice the
     `∑_{i<j}` sum.
  The diagonal terms `⟨ab||ii⟩` and `⟨aa||ij⟩` vanish by antisymmetry.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.Summation

open Finset
open scoped BigOperators

namespace MP2
namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- 【中文】无序对（四分之一求和）形式的 MP2 二级相关能等于卡片中的有序对
双激发求和：

`¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|²/Δ = ∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|²/Δ`.

[English] The MP2 second-order correlation energy in unordered-pair
(quarter-sum) form equals the card's ordered-pair double-excitation sum:

`¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|²/Δ = ∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|²/Δ`. -/
theorem secondOrderEnergy_eq_doubleExcitationSum (M : Model ι) :
    M.secondOrderEnergy = M.doubleExcitationSum := by
  classical
  unfold secondOrderEnergy doubleExcitationSum
  set T : ι → ι → ι → ι → ℝ :=
    fun i j a b => (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b with hT
  -- symmetry in the virtual pair
  have hTab : ∀ i j a b, T i j a b = T i j b a := by
    intro i j a b
    simp only [hT]
    rw [M.eri_swap1 b a i j]
    rw [show M.excitationDenominator i j b a = M.excitationDenominator i j a b by
      unfold excitationDenominator
      ring]
    rw [neg_sq]
  -- symmetry in the occupied pair
  have hTij : ∀ i j a b, T i j a b = T j i a b := by
    intro i j a b
    simp only [hT]
    rw [M.eri_swap2 a b j i]
    rw [show M.excitationDenominator j i a b = M.excitationDenominator i j a b by
      unfold excitationDenominator
      ring]
    rw [neg_sq]
  -- diagonal in the virtual pair
  have hdiagA : ∀ i j a, T i j a a = 0 := by
    intro i j a
    simp [hT, M.eri_self_virtual]
  -- diagonal in the occupied pair
  have hdiagO : ∀ i,
      (∑ a ∈ M.vir, ∑ b ∈ M.vir, if a < b then T i i a b else 0) = 0 := by
    intro i
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a < b
    · simp [hab, hT, M.eri_self_occupied]
    · simp [hab]
  -- inner doubling
  have hinner : ∀ i j,
      2 * (∑ a ∈ M.vir, ∑ b ∈ M.vir, if a < b then T i j a b else 0)
        = ∑ a ∈ M.vir, ∑ b ∈ M.vir, T i j a b := by
    intro i j
    exact two_mul_sum_lt M.vir (T i j) (fun a b => hTab i j a b) (fun a => hdiagA i j a)
  -- lift the inner doubling to the double sum
  have hIH : (∑ i ∈ M.occ, ∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir, T i j a b)
      = 2 * (∑ i ∈ M.occ, ∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
              if a < b then T i j a b else 0) := by
    simp_rw [← hinner]
    simp_rw [Finset.mul_sum]
  -- symmetry of the inner ordered sum under exchange of the occupied pair
  have hsymm : ∀ i j,
      (∑ a ∈ M.vir, ∑ b ∈ M.vir, if a < b then T i j a b else 0)
        = (∑ a ∈ M.vir, ∑ b ∈ M.vir, if a < b then T j i a b else 0) := by
    intro i j
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a < b
    · simp [hab, hTij i j a b]
    · simp [hab]
  -- outer doubling
  have houter := two_mul_sum_lt M.occ
    (fun i j => ∑ a ∈ M.vir, ∑ b ∈ M.vir, if a < b then T i j a b else 0)
    hsymm hdiagO
  rw [hIH, ← houter]
  ring

end Model
end MP2
