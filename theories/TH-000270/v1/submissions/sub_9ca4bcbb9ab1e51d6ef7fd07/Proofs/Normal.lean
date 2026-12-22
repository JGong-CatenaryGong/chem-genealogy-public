import Definitions
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

/-- Prepending a creation operator does not change the normal-ordering sign. -/
lemma normalSign_cons_cre (i : ι) (w : List (Gen ι)) :
    normalSign (Gen.cre i :: w) = normalSign w := by
  simp [normalSign, invCount, Gen.isAnn]

/-- Prepending an annihilation operator multiplies the normal-ordering sign by
`(-1)` for every creation operator in the tail. -/
lemma normalSign_cons_ann (i : ι) (w : List (Gen ι)) :
    normalSign (Gen.ann i :: w) =
      (-1 : ℂ) ^ (w.filter (fun g => g.isCre)).length * normalSign w := by
  simp [normalSign, invCount, Gen.isAnn, pow_add, mul_comm]

lemma normalWord_cons_cre (i : ι) (w : List (Gen ι)) :
    normalWord (Gen.cre i :: w) = Gen.cre i :: normalWord w := by
  simp [normalWord, Gen.isCre, Gen.isAnn, List.filter_cons]

lemma genOp_cre_mul_normalOrderedProduct (i : ι) (w : List (Gen ι)) :
    genOp (A := A) (Gen.cre i) * normalOrderedProduct w =
      normalOrderedProduct (Gen.cre i :: w) := by
  unfold normalOrderedProduct
  rw [normalSign_cons_cre, normalWord_cons_cre]
  rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.mul_smul_comm]
  simp [wordOp]

lemma wordOp_normal_creators_anns (cs as : List (Gen ι))
    (hcs : ∀ g ∈ cs, g.isCre = true) (has : ∀ g ∈ as, g.isAnn = true) :
    normalWord (cs ++ as) = cs ++ as := by
  unfold normalWord
  have hcs_ann : ∀ g ∈ cs, g.isAnn = false := by
    intro g hg
    have h := hcs g hg
    cases g <;> simp_all [Gen.isCre, Gen.isAnn]
  have has_cre : ∀ g ∈ as, g.isCre = false := by
    intro g hg
    have h := has g hg
    cases g <;> simp_all [Gen.isCre, Gen.isAnn]
  have h1 : List.filter (fun g : Gen ι => g.isCre) (cs ++ as) = cs := by
    rw [List.filter_append, List.filter_eq_self.mpr hcs,
      List.filter_eq_nil_iff.mpr (by intro g hg; simp [has_cre g hg]), List.append_nil]
  have h2 : List.filter (fun g : Gen ι => g.isAnn) (cs ++ as) = as := by
    rw [List.filter_append,
      List.filter_eq_nil_iff.mpr (by intro g hg; simp [hcs_ann g hg]),
      List.nil_append, List.filter_eq_self.mpr has]
  rw [h1, h2]

lemma normalWord_ann_cons_creators_anns (i : ι) (cs as : List (Gen ι))
    (hcs : ∀ g ∈ cs, g.isCre = true) (has : ∀ g ∈ as, g.isAnn = true) :
    normalWord (Gen.ann i :: (cs ++ as)) = cs ++ Gen.ann i :: as := by
  unfold normalWord
  have hcs_ann : ∀ g ∈ cs, g.isAnn = false := by
    intro g hg
    have h := hcs g hg
    cases g <;> simp_all [Gen.isCre, Gen.isAnn]
  have has_cre : ∀ g ∈ as, g.isCre = false := by
    intro g hg
    have h := has g hg
    cases g <;> simp_all [Gen.isCre, Gen.isAnn]
  have h1 : List.filter (fun g : Gen ι => g.isCre) (Gen.ann i :: (cs ++ as)) = cs := by
    rw [List.filter_cons_of_neg (by simp [Gen.isCre]),
      List.filter_append, List.filter_eq_self.mpr hcs,
      List.filter_eq_nil_iff.mpr (by intro g hg; simp [has_cre g hg]), List.append_nil]
  have h2 : List.filter (fun g : Gen ι => g.isAnn) (Gen.ann i :: (cs ++ as)) = Gen.ann i :: as := by
    rw [List.filter_cons_of_pos (by simp [Gen.isAnn]),
      List.filter_append,
      List.filter_eq_nil_iff.mpr (by intro g hg; simp [hcs_ann g hg]),
      List.nil_append, List.filter_eq_self.mpr has]
  rw [h1, h2]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma genOp_mul_algebraMap_mul (g : Gen ι) (c : ℂ) (x : A) :
    genOp (A := A) g * (algebraMap ℂ A c * x) =
      algebraMap ℂ A c * (genOp g * x) := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.mul_smul_comm]

lemma genOp_ann_mul_wordOp_creators_anns (i : ι) (cs as : List (Gen ι))
    (hcs : ∀ g ∈ cs, g.isCre = true) (has : ∀ g ∈ as, g.isAnn = true) :
    genOp (A := A) (Gen.ann i) * wordOp (cs ++ as) =
      algebraMap ℂ A ((-1 : ℂ) ^ cs.length) *
          wordOp (normalWord (Gen.ann i :: (cs ++ as)))
      + ∑ k : Fin cs.length,
          algebraMap ℂ A (((-1 : ℂ) ^ (k : ℕ)) *
              contraction (Gen.ann i) (cs.get k)) *
            wordOp ((cs.eraseIdx (k : ℕ)) ++ as) := by
  induction cs with
  | nil =>
    have hnorm : normalWord (Gen.ann i :: as) = Gen.ann i :: as := by
      have := normalWord_ann_cons_creators_anns i [] as (by simp) has
      simpa using this
    simp only [List.nil_append, List.length_nil, pow_zero, map_one, one_mul,
      Fin.sum_univ_zero]
    rw [hnorm]
    simp [wordOp]
  | cons C cs' ih =>
    have hC : C.isCre = true := hcs C (by simp)
    have hcs' : ∀ g ∈ cs', g.isCre = true := by
      intro g hg; exact hcs g (by simp [hg])
    have ih' := ih hcs'
    cases C with
    | ann j => simp [Gen.isCre] at hC
    | cre j =>
      have hAC : genOp (A := A) (Gen.ann i) * genOp (Gen.cre j) =
          - (genOp (Gen.cre j) * genOp (Gen.ann i)) +
            algebraMap ℂ A (contraction (Gen.ann i) (Gen.cre j)) := by
        have hcar := FermionCAR.ann_cre (ι := ι) (A := A) i j
        simp only [genOp_ann, genOp_cre, contraction_ann_cre]
        calc
          FermionCAR.ann i * FermionCAR.cre j =
              (FermionCAR.ann i * FermionCAR.cre j +
                FermionCAR.cre j * FermionCAR.ann i) -
                FermionCAR.cre j * FermionCAR.ann i := by abel
          _ = (algebraMap ℂ A) (kronDelta i j) -
                FermionCAR.cre j * FermionCAR.ann i := by rw [hcar]
          _ = - (FermionCAR.cre j * FermionCAR.ann i) +
                (algebraMap ℂ A) (kronDelta i j) := by abel
      have hword : wordOp ((Gen.cre j :: cs') ++ as) =
          genOp (A := A) (Gen.cre j) * wordOp (cs' ++ as) := by
        simp [wordOp]
      have hnormal : normalWord (Gen.ann i :: (Gen.cre j :: cs') ++ as) =
          Gen.cre j :: normalWord (Gen.ann i :: (cs' ++ as)) := by
        change normalWord (Gen.ann i :: ((Gen.cre j :: cs') ++ as)) =
          Gen.cre j :: normalWord (Gen.ann i :: (cs' ++ as))
        rw [normalWord_ann_cons_creators_anns i (Gen.cre j :: cs') as
          (by
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · simp
            · exact hcs' g hg) has]
        rw [normalWord_ann_cons_creators_anns i cs' as hcs' has]
        simp
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_cons_zero, List.get_cons_succ, List.eraseIdx_zero,
        pow_zero, one_mul]
      rw [hword, ← mul_assoc, hAC, add_mul, neg_mul, mul_assoc, ih', mul_add, neg_add]
      have hnormalTerm : -(genOp (A := A) (Gen.cre j) *
          (algebraMap ℂ A ((-1 : ℂ) ^ cs'.length) *
            wordOp (normalWord (Gen.ann i :: (cs' ++ as))))) =
          algebraMap ℂ A ((-1 : ℂ) ^ (cs'.length + 1)) *
            wordOp (Gen.cre j :: normalWord (Gen.ann i :: (cs' ++ as))) := by
        rw [genOp_mul_algebraMap_mul]
        rw [show genOp (A := A) (Gen.cre j) *
            wordOp (normalWord (Gen.ann i :: (cs' ++ as))) =
            wordOp (Gen.cre j :: normalWord (Gen.ann i :: (cs' ++ as))) from rfl]
        rw [← neg_mul, ← map_neg]
        congr 2
        rw [pow_succ]
        ring
      have htail : -(genOp (A := A) (Gen.cre j) *
          (∑ k' : Fin cs'.length,
            algebraMap ℂ A (((-1 : ℂ) ^ (k' : ℕ)) *
                contraction (Gen.ann i) (cs'.get k')) *
              wordOp ((cs'.eraseIdx (k' : ℕ)) ++ as))) =
          ∑ k' : Fin cs'.length,
            algebraMap ℂ A (((-1 : ℂ) ^ ((k' : ℕ) + 1)) *
                contraction (Gen.ann i) (cs'.get k')) *
              wordOp (((Gen.cre j :: cs').eraseIdx ((k' : ℕ) + 1)) ++ as) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro k' _
        rw [genOp_mul_algebraMap_mul]
        rw [show genOp (A := A) (Gen.cre j) *
            wordOp ((cs'.eraseIdx (k' : ℕ)) ++ as) =
            wordOp ((Gen.cre j :: cs'.eraseIdx (k' : ℕ)) ++ as) from by simp [wordOp]]
        simp only [List.eraseIdx_cons_succ]
        rw [← neg_mul, ← map_neg]
        congr 2
        rw [pow_succ]
        ring
      rw [hnormalTerm, htail]
      have hnormal3 : normalWord (Gen.ann i :: ((Gen.cre j :: cs') ++ as)) =
          Gen.cre j :: normalWord (Gen.ann i :: (cs' ++ as)) := by
        rw [List.cons_append]
        exact hnormal
      rw [hnormal3]
      simp [List.eraseIdx_zero, List.get_cons_zero, List.get_cons_succ,
        List.eraseIdx_cons_succ, Fin.val_succ, pow_zero, one_mul]
      abel

end WICK
