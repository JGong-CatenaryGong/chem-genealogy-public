import Definitions
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

open scoped BigOperators

namespace WICK
variable {ι : Type*} [DecidableEq ι]

/-- The positions of the creation operators in a word. -/
def creatorPositions (w : List (Gen ι)) : List (Fin w.length) :=
  (List.finRange w.length).filter (fun j => (w.get j).isCre)

lemma get_cons_succ_fin {α : Type*} (a : α) (l : List α) (x : Fin l.length) :
    (a :: l).get x.succ = l.get x := by simp

lemma map_get_creatorPositions (w : List (Gen ι)) :
    (creatorPositions w).map (fun j => w.get j) = w.filter (fun g => g.isCre) := by
  induction w with
  | nil => simp [creatorPositions]
  | cons B rest ih =>
    rw [creatorPositions]
    simp only [List.length_cons]
    rw [List.finRange_succ]
    by_cases hB : B.isCre = true
    · rw [List.filter_cons_of_pos (by simpa using hB)]
      rw [List.filter_cons_of_pos (p := fun g : Gen ι => g.isCre) hB]
      simp only [List.map_cons, List.get_cons_zero]
      congr 1
      rw [List.filter_map]
      simp only [Function.comp_def, get_cons_succ_fin, List.map_map]
      change List.map (fun x => rest.get x) (creatorPositions rest) = rest.filter (fun g => g.isCre)
      exact ih
    · rw [List.filter_cons_of_neg (by simp [hB])]
      rw [List.filter_cons_of_neg (p := fun g : Gen ι => g.isCre) (by simp [hB])]
      rw [List.filter_map]
      simp only [Function.comp_def, get_cons_succ_fin, List.map_map]
      change List.map (fun x => rest.get x) (creatorPositions rest) = rest.filter (fun g => g.isCre)
      exact ih

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma length_creatorPositions (w : List (Gen ι)) :
    (creatorPositions w).length = (w.filter (fun g => g.isCre)).length := by
  have h := congrArg List.length (map_get_creatorPositions w)
  simpa using h

lemma mem_creatorPositions (w : List (Gen ι)) (j : Fin w.length) :
    j ∈ creatorPositions w ↔ (w.get j).isCre = true := by
  simp [creatorPositions, List.mem_filter, List.mem_finRange]

lemma nodup_creatorPositions (w : List (Gen ι)) : (creatorPositions w).Nodup := by
  unfold creatorPositions
  exact (List.nodup_finRange w.length).filter _

noncomputable def creatorPosIndex (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) : Fin (creatorPositions w).length :=
  ⟨k, by rw [length_creatorPositions w]; exact k.isLt⟩

noncomputable def creatorPos (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) : Fin w.length :=
  (creatorPositions w).get (creatorPosIndex w k)

lemma get_map_get {α β : Type*} (f : α → β) (l : List α) (i : Fin l.length) :
    (l.map f).get ⟨i, by simp [List.length_map]⟩ = f (l.get i) := by
  simp [List.get_eq_getElem, List.getElem_map]

lemma get_creatorPos (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    w.get (creatorPos w k) = (w.filter (fun g => g.isCre)).get k := by
  have hm := map_get_creatorPositions w
  have hkmap : (k : ℕ) < ((creatorPositions w).map (fun j => w.get j)).length := by
    rw [hm]; exact k.isLt
  have hkpos : (k : ℕ) < (creatorPositions w).length := by
    rw [length_creatorPositions w]; exact k.isLt
  have h4 : ((creatorPositions w).map (fun j => w.get j))[(k : ℕ)]? =
      (w.filter (fun g => g.isCre))[(k : ℕ)]? := by rw [hm]
  rw [List.getElem?_map, List.getElem?_eq_getElem hkpos,
    List.getElem?_eq_getElem k.isLt] at h4
  simp only [Option.map_some, Option.some.injEq] at h4
  have hidx : (creatorPositions w)[(k : ℕ)] = creatorPos w k := by
    simp [creatorPos, creatorPosIndex, List.get_eq_getElem]
  rw [hidx] at h4
  simpa [List.get_eq_getElem] using h4

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma creatorPositions_cons_cre (B : Gen ι) (rest : List (Gen ι)) (hB : B.isCre = true) :
    creatorPositions (B :: rest) = 0 :: (creatorPositions rest).map Fin.succ := by
  unfold creatorPositions
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons_of_pos (by simpa using hB)]
  congr 1
  rw [List.filter_map]
  simp [Function.comp_def, get_cons_succ_fin]

lemma creatorPositions_cons_ann (B : Gen ι) (rest : List (Gen ι)) (hB : B.isCre = false) :
    creatorPositions (B :: rest) = (creatorPositions rest).map Fin.succ := by
  unfold creatorPositions
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons_of_neg (by simp [hB])]
  rw [List.filter_map]
  simp [Function.comp_def, get_cons_succ_fin]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma sum_creatorPos {M : Type*} [AddCommMonoid M] (w : List (Gen ι))
    (f : Fin w.length → M) :
    (∑ j : Fin w.length, if (w.get j).isCre = true then f j else 0) =
      ∑ k : Fin (w.filter (fun g => g.isCre)).length, f (creatorPos w k) := by
  classical
  let s : Finset (Fin w.length) :=
    Finset.univ.filter (fun j => (w.get j).isCre = true)
  have hL : (∑ j : Fin w.length, if (w.get j).isCre = true then f j else 0) =
      ∑ j ∈ s, f j := by
    rw [← Finset.sum_filter]
  rw [hL]
  symm
  refine Finset.sum_bij (fun k _ => creatorPos w k) ?_ ?_ ?_ ?_
  · intro k _
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [get_creatorPos]
    exact (List.mem_filter.mp (List.get_mem _ k)).2
  · intro k1 _ k2 _ h
    have hnd := nodup_creatorPositions w
    have h' : (creatorPositions w).get (creatorPosIndex w k1) =
        (creatorPositions w).get (creatorPosIndex w k2) := h
    have hidx := (List.Nodup.get_inj_iff hnd).mp h'
    have hval : (k1 : ℕ) = (k2 : ℕ) := by
      simpa [creatorPosIndex] using congrArg Fin.val hidx
    exact Fin.ext hval
  · intro j hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjpos : j ∈ creatorPositions w := (mem_creatorPositions w j).mpr hj
    rw [List.mem_iff_get] at hjpos
    obtain ⟨kp, hkp⟩ := hjpos
    refine ⟨⟨kp.val, by rw [← length_creatorPositions w]; exact kp.isLt⟩, ?_, ?_⟩
    · simp
    · have hkidx : creatorPosIndex w ⟨kp.val, by
          rw [← length_creatorPositions w]; exact kp.isLt⟩ = kp := by
        apply Fin.ext
        rfl
      simp only [creatorPos, hkidx]
      simpa [List.get_eq_getElem] using hkp
  · intro k _
    rfl

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

/-- Number of creation operators before the position `j`. -/
noncomputable def creatorRank (w : List (Gen ι)) (j : Fin w.length) : ℕ :=
  ((w.take (j : ℕ)).filter (fun g => g.isCre)).length

lemma filter_cre_eraseIdx_cre (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    (w.eraseIdx (j : ℕ)).filter (fun g => g.isCre) =
      (w.filter (fun g => g.isCre)).eraseIdx (creatorRank w j) := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons B rest ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hB : B.isCre = true := by simpa using hj
      simp [creatorRank, hB]
    · have hj' : (rest.get j').isCre = true := by
        simpa [get_cons_succ_fin] using hj
      have ih' := ih j' hj'
      have herase : (B :: rest).eraseIdx (j'.succ : ℕ) = B :: rest.eraseIdx (j' : ℕ) := by
        simpa using List.eraseIdx_cons_succ (a := B) (as := rest) (i := (j' : ℕ))
      by_cases hB : B.isCre = true
      · have hrank : creatorRank (B :: rest) j'.succ = creatorRank rest j' + 1 := by
          simp [creatorRank, List.take_succ_cons, hB]
        rw [herase, List.filter_cons_of_pos hB, ih', hrank]
        rw [List.filter_cons_of_pos hB, List.eraseIdx_cons_succ]
      · have hB' : B.isCre = false := by simpa using hB
        have hrank : creatorRank (B :: rest) j'.succ = creatorRank rest j' := by
          simp [creatorRank, List.take_succ_cons, hB']
        rw [herase, List.filter_cons_of_neg (by simp [hB']), ih', hrank]
        rw [List.filter_cons_of_neg (by simp [hB'])]

lemma filter_ann_eraseIdx_cre (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    (w.eraseIdx (j : ℕ)).filter (fun g => g.isAnn) =
      w.filter (fun g => g.isAnn) := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons B rest ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hB : B.isCre = true := by simpa using hj
      have hBann : B.isAnn = false := by
        cases B <;> simp_all [Gen.isCre, Gen.isAnn]
      simp [hBann]
    · have hj' : (rest.get j').isCre = true := by
        simpa [get_cons_succ_fin] using hj
      have ih' := ih j' hj'
      have herase : (B :: rest).eraseIdx (j'.succ : ℕ) = B :: rest.eraseIdx (j' : ℕ) := by
        simpa using List.eraseIdx_cons_succ (a := B) (as := rest) (i := (j' : ℕ))
      by_cases hB : B.isAnn = true
      · rw [herase, List.filter_cons_of_pos hB, List.filter_cons_of_pos hB, ih']
      · have hB' : B.isAnn = false := by simpa using hB
        rw [herase, List.filter_cons_of_neg (by simp [hB']),
          List.filter_cons_of_neg (by simp [hB']), ih']

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma creatorRank_lt_length (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    creatorRank w j < (w.filter (fun g => g.isCre)).length := by
  unfold creatorRank
  have hsplit : (w.filter (fun g => g.isCre)).length =
      ((w.take (j : ℕ)).filter (fun g => g.isCre)).length +
        ((w.drop (j : ℕ)).filter (fun g => g.isCre)).length := by
    conv_lhs => rw [← List.take_append_drop (j : ℕ) w]
    rw [List.filter_append, List.length_append]
  have hdrop : 0 < ((w.drop (j : ℕ)).filter (fun g => g.isCre)).length := by
    have hcons : w.drop (j : ℕ) = w.get j :: w.drop ((j : ℕ) + 1) := by
      simpa [List.get_eq_getElem] using List.drop_eq_getElem_cons (l := w) (i := (j : ℕ)) j.isLt
    rw [hcons, List.filter_cons_of_pos hj]
    simp
  omega

lemma length_filter_eraseIdx_cre (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    (w.filter (fun g => g.isCre)).length =
      ((w.eraseIdx (j : ℕ)).filter (fun g => g.isCre)).length + 1 := by
  rw [filter_cre_eraseIdx_cre w j hj, List.length_eraseIdx]
  have hlt := creatorRank_lt_length w j hj
  simp [hlt]
  omega

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

/-- Number of annihilation operators before the position `j`. -/
noncomputable def annBefore (w : List (Gen ι)) (j : Fin w.length) : ℕ :=
  ((w.take (j : ℕ)).filter (fun g => g.isAnn)).length

lemma invCount_eraseIdx_cre (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    invCount w = invCount (w.eraseIdx (j : ℕ)) + annBefore w j := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons B rest ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hB : B.isCre = true := by simpa using hj
      have hBann : B.isAnn = false := by
        cases B <;> simp_all [Gen.isCre, Gen.isAnn]
      simp [invCount, annBefore, hBann]
    · have hj' : (rest.get j').isCre = true := by
        simpa [get_cons_succ_fin] using hj
      have ih' := ih j' hj'
      have hcount := length_filter_eraseIdx_cre rest j' hj'
      have herase : (B :: rest).eraseIdx (j'.succ : ℕ) = B :: rest.eraseIdx (j' : ℕ) := by
        simpa using List.eraseIdx_cons_succ (a := B) (as := rest) (i := (j' : ℕ))
      by_cases hB : B.isAnn = true
      · have hBcre : B.isCre = false := by
          cases B <;> simp_all [Gen.isCre, Gen.isAnn]
        rw [herase]
        have hfilt : List.filter (fun g => g.isAnn) (B :: List.take (j' : ℕ) rest) =
            B :: List.filter (fun g => g.isAnn) (List.take (j' : ℕ) rest) :=
          List.filter_cons_of_pos hB
        simp only [invCount, annBefore, List.take_succ_cons, Fin.val_succ, hB, hBcre,
          Bool.false_eq_true, ↓reduceIte, ite_false, hfilt, List.length_cons]
        rw [ih', hcount]
        simp only [annBefore]
        omega
      · have hB' : B.isAnn = false := by simpa using hB
        have hBcre : B.isCre = true := by
          cases B <;> simp_all [Gen.isCre, Gen.isAnn]
        rw [herase]
        have hfilt : List.filter (fun g => g.isAnn) (B :: List.take (j' : ℕ) rest) =
            List.filter (fun g => g.isAnn) (List.take (j' : ℕ) rest) :=
          List.filter_cons_of_neg (by simp [hB'])
        simp only [invCount, annBefore, List.take_succ_cons, Fin.val_succ, hB', hBcre,
          Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons]
        rw [ih']
        simp only [annBefore]
        omega

end WICK
