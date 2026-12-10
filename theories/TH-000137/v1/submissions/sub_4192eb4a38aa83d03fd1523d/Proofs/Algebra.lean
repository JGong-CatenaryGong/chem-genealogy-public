import Definitions

/-!
# Polynomial (Lagrange) lemmas behind the Bateman residue sum

理论卡 TH-000137 的留数求和满足 Bateman 链的初值条件，等价于恒等式
`∑_{k ≤ n} 1 / ∏_{j ≤ n, j ≠ k} (λ_j - λ_k) = 0`（`n ≥ 1`），即交错和在 `t = 0` 处为零。
本模块用 Lagrange 插值的单位分解多项式证明该恒等式：以节点 `v k` 上的插值基多项式
`∏_{j ≠ k} (X - v j)` 的加权和为一个常数多项式，比较 `X^{|s|-1}` 的系数即得所需求和。

The residue sum of the Bateman solution satisfies the chain initial condition precisely
because of the classical identity `∑_{k} 1 / ∏_{j ≠ k} (λ_j - λ_k) = 0` (`|s| ≥ 2`), i.e.
the alternating sum vanishes at `t = 0`. We prove it by Lagrange interpolation: the
weighted sum of the node polynomials `∏_{j ≠ k} (X - v j)` is a constant polynomial, and
comparing the coefficients of `X^{|s|-1}` gives the identity.
-/

namespace Bateman

open Polynomial Finset
open scoped BigOperators

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Product of the linear factors at all nodes of `s` except `k`.
节点集 `s` 中除 `k` 以外所有节点的线性因子之积。 -/
def nodePoly (v : ι → ℝ) (s : Finset ι) (k : ι) : ℝ[X] :=
  ∏ j ∈ s.erase k, (X - C (v j))

/-- `nodePoly v s k` is monic. -/
lemma nodePoly_monic (v : ι → ℝ) (s : Finset ι) (k : ι) : (nodePoly v s k).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

/-- The degree of `nodePoly v s k` is the number of nodes other than `k`. -/
lemma nodePoly_natDegree (v : ι → ℝ) (s : Finset ι) (k : ι) :
    (nodePoly v s k).natDegree = (s.erase k).card := by
  rw [nodePoly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

/-- Evaluation of `nodePoly` is the product of the differences `x - v j`.
`nodePoly` 在 `x` 处的取值是差 `x - v j` 之积。 -/
lemma nodePoly_eval (v : ι → ℝ) (s : Finset ι) (k : ι) (x : ℝ) :
    (nodePoly v s k).eval x = ∏ j ∈ s.erase k, (x - v j) := by
  rw [nodePoly, eval_prod]
  simp

/-- Evaluation of a finite polynomial sum is the sum of the evaluations.
多项式有限和的取值等于取值的有限和。 -/
lemma eval_sum_finset (x : ℝ) (t : Finset ι) (g : ι → ℝ[X]) :
    (∑ k ∈ t, g k).eval x = ∑ k ∈ t, (g k).eval x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, eval_add, ih]

/-- **Lagrange partition of unity.**  For pairwise distinct nodes `v k` (`k ∈ s`), the
weighted node polynomials form the constant polynomial `(-1)^{|s|-1}`.
**Lagrange 单位分解**：节点两两互异时，加权节点多项式之和为常数多项式 `(-1)^{|s|-1}`。 -/
lemma lagrange_partition (s : Finset ι) (v : ι → ℝ) (hs : s.Nonempty)
    (hv : ∀ a ∈ s, ∀ b ∈ s, v a = v b → a = b) :
    (∑ k ∈ s, C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) * nodePoly v s k)
      = C ((-1 : ℝ) ^ (s.card - 1)) := by
  classical
  set P : ℝ[X] := (∑ k ∈ s, C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) * nodePoly v s k)
      - C ((-1 : ℝ) ^ (s.card - 1)) with hP
  have hroot : ∀ i ∈ s, P.eval (v i) = 0 := by
    intro i hi
    have hcardi : (s.erase i).card = s.card - 1 := by
      rw [card_erase_of_mem hi]
    have hne : (∏ j ∈ s.erase i, (v j - v i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hji' : v j ≠ v i := by
        intro h
        exact hji (hv j (mem_erase.mp hj).2 i hi h)
      exact sub_ne_zero.mpr hji'
    have hprod : (∏ j ∈ s.erase i, (v i - v j)) =
        (-1 : ℝ) ^ ((s.erase i).card) * (∏ j ∈ s.erase i, (v j - v i)) := by
      calc (∏ j ∈ s.erase i, (v i - v j))
          = ∏ j ∈ s.erase i, (-(v j - v i)) := by
            exact Finset.prod_congr rfl (fun j _ => by ring)
        _ = (-1 : ℝ) ^ ((s.erase i).card) * ∏ j ∈ s.erase i, (v j - v i) :=
            Finset.prod_neg _
    have hsingle : (∑ k ∈ s, (C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) *
        nodePoly v s k).eval (v i)) = ((-1 : ℝ) ^ (s.card - 1)) := by
      rw [Finset.sum_eq_single i]
      · rw [eval_mul, eval_C, nodePoly_eval, hprod, hcardi]
        field_simp [hne]
      · intro k _ hki
        rw [eval_mul, eval_C, nodePoly_eval]
        have hmem : i ∈ s.erase k := mem_erase.mpr ⟨fun h => hki h.symm, hi⟩
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem (by simp))
      · intro hi'; exact absurd hi hi'
    rw [hP, eval_sub, eval_C, eval_sum_finset, hsingle]
    ring
  have hdeg : P.natDegree < s.card := by
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
    have h1 : (∑ k ∈ s, C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) * nodePoly v s k).natDegree ≤
        s.card - 1 := by
      refine natDegree_sum_le_of_forall_le s _ ?_
      intro k hk
      have h2 : (C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) * nodePoly v s k).natDegree ≤
          (nodePoly v s k).natDegree := natDegree_C_mul_le _ _
      rw [nodePoly_natDegree] at h2
      have h3 : (s.erase k).card ≤ s.card - 1 := by
        rw [card_erase_of_mem hk]
      exact le_trans h2 h3
    have h2 : (C ((-1 : ℝ) ^ (s.card - 1)) : ℝ[X]).natDegree ≤ s.card - 1 := by
      rw [natDegree_C]
      omega
    calc P.natDegree ≤ max _ _ := natDegree_sub_le _ _
      _ ≤ s.card - 1 := max_le h1 h2
      _ < s.card := by omega
  have hzero : P = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (ι := {x // x ∈ s}) (f := fun i => v i)
      (fun a b hab => Subtype.ext (hv a.1 a.2 b.1 b.2 hab))
      (fun i => hroot i.1 i.2) (by simpa using hdeg)
  rw [hP] at hzero
  exact sub_eq_zero.mp hzero

/-- Coefficients are additive over finite polynomial sums.
系数在多项式有限和下可加。 -/
lemma coeff_sum_finset (n : ℕ) (t : Finset ι) (g : ι → ℝ[X]) :
    (∑ k ∈ t, g k).coeff n = ∑ k ∈ t, (g k).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coeff_add, ih]

/-- **Vanishing of the alternating residue sum.**  For pairwise distinct real nodes
`v k`, `k ∈ s`, with at least two nodes, `∑_{k ∈ s} 1 / ∏_{j ≠ k} (v j - v k) = 0`.
This is the card's statement that the alternating sum vanishes at `t = 0` for `n > 1`.
**交错留数和的零点性质**：节点两两互异且至少两个节点时，
`∑_{k ∈ s} 1 / ∏_{j ≠ k} (v j - v k) = 0`。 -/
lemma sum_inv_prod_zero (s : Finset ι) (v : ι → ℝ) (hcard : 2 ≤ s.card)
    (hv : ∀ a ∈ s, ∀ b ∈ s, v a = v b → a = b) :
    (∑ k ∈ s, (∏ j ∈ s.erase k, (v j - v k))⁻¹) = 0 := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hpart := lagrange_partition s v hne hv
  have hcoeffL :
      (∑ k ∈ s, C ((∏ j ∈ s.erase k, (v j - v k))⁻¹) * nodePoly v s k).coeff
        (s.card - 1) = ∑ k ∈ s, (∏ j ∈ s.erase k, (v j - v k))⁻¹ := by
    rw [coeff_sum_finset]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Polynomial.coeff_C_mul]
    have hmonic : (nodePoly v s k).Monic := nodePoly_monic v s k
    have hdeg : (nodePoly v s k).natDegree = s.card - 1 := by
      rw [nodePoly_natDegree, card_erase_of_mem hk]
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  have hcoeffR : (C ((-1 : ℝ) ^ (s.card - 1)) : ℝ[X]).coeff (s.card - 1) = 0 := by
    rw [Polynomial.coeff_C]
    have hne' : s.card - 1 ≠ 0 := by omega
    simp [hne']
  rw [hpart, hcoeffR] at hcoeffL
  exact hcoeffL.symm

end

end Bateman
