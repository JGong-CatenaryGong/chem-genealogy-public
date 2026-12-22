import Proofs.Normal
import Proofs.Positions

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma ann_term_creatorPos (i : ι) (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    algebraMap ℂ A (normalSign w * ((-1 : ℂ) ^ (k : ℕ)) *
        contraction (Gen.ann i) ((w.filter (fun g => g.isCre)).get k)) *
      wordOp ((w.filter (fun g => g.isCre)).eraseIdx k ++ w.filter (fun g => g.isAnn)) =
    algebraMap ℂ A (((-1 : ℂ) ^ (creatorPos w k : ℕ)) *
        contraction (Gen.ann i) (w.get (creatorPos w k))) *
      normalOrderedProduct (w.eraseIdx (creatorPos w k : ℕ)) := by
  have hget : (w.filter (fun g => g.isCre)).get k = w.get (creatorPos w k) :=
    (get_creatorPos w k).symm
  have hword : (w.filter (fun g => g.isCre)).eraseIdx k ++ w.filter (fun g => g.isAnn) =
      normalWord (w.eraseIdx (creatorPos w k : ℕ)) :=
    (normalWord_eraseIdx_creatorPos w k).symm
  have hsign := normalSign_creatorPos_mul w k
  rw [hget, hword, normalOrderedProduct, hsign]
  rw [← mul_assoc, ← map_mul]
  congr 1
  ring

lemma ann_term_zero_of_not_cre (i : ι) (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = false) :
    algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
        contraction (Gen.ann i) (w.get j)) *
      normalOrderedProduct (w.eraseIdx (j : ℕ)) = 0 := by
  cases hg : w.get j with
  | cre m =>
    rw [hg] at hj
    simp [Gen.isCre] at hj
  | ann m =>
    simp [contraction]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma genOp_ann_mul_normalOrderedProduct (i : ι) (w : List (Gen ι)) :
    genOp (A := A) (Gen.ann i) * normalOrderedProduct w =
      normalOrderedProduct (Gen.ann i :: w) +
      ∑ j : Fin w.length,
        algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
            contraction (Gen.ann i) (w.get j)) *
          normalOrderedProduct (w.eraseIdx (j : ℕ)) := by
  let cs := w.filter (fun g => g.isCre)
  let as := w.filter (fun g => g.isAnn)
  have hcs : ∀ g ∈ cs, g.isCre = true := by
    intro g hg; exact (List.mem_filter.mp hg).2
  have has : ∀ g ∈ as, g.isAnn = true := by
    intro g hg; exact (List.mem_filter.mp hg).2
  have hnormalWord : normalWord w = cs ++ as := rfl
  have hcreators := genOp_ann_mul_wordOp_creators_anns (A := A) i cs as hcs has
  have hnormalTerm :
      algebraMap ℂ A (normalSign w) *
        (algebraMap ℂ A ((-1 : ℂ) ^ cs.length) *
          wordOp (normalWord (Gen.ann i :: (cs ++ as)))) =
      normalOrderedProduct (Gen.ann i :: w) := by
    have hnormal2 : normalWord (Gen.ann i :: w) = cs ++ Gen.ann i :: as := by
      unfold normalWord cs as
      simp [List.filter_cons, Gen.isCre, Gen.isAnn, List.filter_append]
    rw [normalWord_ann_cons_creators_anns i cs as hcs has, normalOrderedProduct, hnormal2,
      ← mul_assoc, ← map_mul]
    congr 1
    rw [normalSign_cons_ann i w]
    simp only [cs]
    ring
  have hsumTerm :
      algebraMap ℂ A (normalSign w) *
        (∑ k : Fin cs.length,
          algebraMap ℂ A (((-1 : ℂ) ^ (k : ℕ)) * contraction (Gen.ann i) (cs.get k)) *
            wordOp ((cs.eraseIdx (k : ℕ)) ++ as)) =
      ∑ j : Fin w.length,
        algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) * contraction (Gen.ann i) (w.get j)) *
          normalOrderedProduct (w.eraseIdx (j : ℕ)) := by
    let G : Fin w.length → A := fun j =>
      algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) * contraction (Gen.ann i) (w.get j)) *
        normalOrderedProduct (w.eraseIdx (j : ℕ))
    have hsum_creatorPos : (∑ k : Fin cs.length, G (creatorPos w k)) =
        ∑ j : Fin w.length, G j := by
      rw [← sum_creatorPos w G]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases h : (w.get j).isCre = true
      · rw [if_pos h]
      · rw [if_neg h]
        have h' : (w.get j).isCre = false := by simpa using h
        exact (ann_term_zero_of_not_cre (A := A) i w j h').symm
    rw [Finset.mul_sum]
    calc
      ∑ k : Fin cs.length,
          algebraMap ℂ A (normalSign w) *
            (algebraMap ℂ A (((-1 : ℂ) ^ (k : ℕ)) * contraction (Gen.ann i) (cs.get k)) *
              wordOp ((cs.eraseIdx (k : ℕ)) ++ as))
          = ∑ k : Fin cs.length,
              algebraMap ℂ A (normalSign w * ((-1 : ℂ) ^ (k : ℕ)) *
                  contraction (Gen.ann i) (cs.get k)) *
                wordOp ((cs.eraseIdx (k : ℕ)) ++ as) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [← mul_assoc, ← map_mul]
            ring_nf
      _ = ∑ k : Fin cs.length, G (creatorPos w k) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            simpa [G, cs, as] using ann_term_creatorPos (A := A) i w k
      _ = ∑ j : Fin w.length, G j := hsum_creatorPos
  rw [normalOrderedProduct, hnormalWord, genOp_mul_algebraMap_mul, hcreators,
    mul_add, hnormalTerm, hsumTerm]

lemma genOp_mul_normalOrderedProduct (g : Gen ι) (w : List (Gen ι)) :
    genOp (A := A) g * normalOrderedProduct w =
      normalOrderedProduct (g :: w) +
      ∑ j : Fin w.length,
        algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) * contraction g (w.get j)) *
          normalOrderedProduct (w.eraseIdx (j : ℕ)) := by
  cases g with
  | ann i => exact genOp_ann_mul_normalOrderedProduct i w
  | cre i =>
    have hsum : (∑ j : Fin w.length,
        algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) * contraction (Gen.cre i) (w.get j)) *
          normalOrderedProduct (w.eraseIdx (j : ℕ))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [contraction]
    rw [hsum, add_zero]
    exact genOp_cre_mul_normalOrderedProduct (A := A) i w

end WICK
