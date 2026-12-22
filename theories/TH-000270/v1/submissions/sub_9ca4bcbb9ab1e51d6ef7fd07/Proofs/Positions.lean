import Proofs.Filter

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma getElem_of_eq {α : Type*} {l₁ l₂ : List α} {i : ℕ} (h : l₁ = l₂)
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i] = l₂[i] := by
  have hh := congrArg (fun l => l[i]?) h
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hh
  exact Option.some.inj hh

lemma creatorPos_val_eq_getElem (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    (creatorPos w k : ℕ) =
      ((creatorPositions w)[(k : ℕ)]'(by
        rw [length_creatorPositions w]; exact k.isLt)).val := by
  simp [creatorPos, creatorPosIndex, List.get_eq_getElem]

lemma creatorPos_val_cons_cre_zero (B : Gen ι) (rest : List (Gen ι))
    (hB : B.isCre = true) (k : Fin ((B :: rest).filter (fun g => g.isCre)).length)
    (hk : (k : ℕ) = 0) :
    (creatorPos (B :: rest) k : ℕ) = 0 := by
  have hlist := creatorPositions_cons_cre B rest hB
  rw [creatorPos_val_eq_getElem]
  have hkpos : (k : ℕ) < (creatorPositions (B :: rest)).length := by
    rw [length_creatorPositions (B :: rest)]; exact k.isLt
  have h2 : (k : ℕ) < (0 :: (creatorPositions rest).map Fin.succ).length := by
    rw [← hlist]; exact hkpos
  have hEq := getElem_of_eq hlist hkpos h2
  rw [hEq]
  simp [hk]

lemma creatorPos_val_cons_cre_succ (B : Gen ι) (rest : List (Gen ι))
    (hB : B.isCre = true) (k : Fin ((B :: rest).filter (fun g => g.isCre)).length)
    (j : Fin (rest.filter (fun g => g.isCre)).length)
    (hk : (k : ℕ) = (j : ℕ) + 1) :
    (creatorPos (B :: rest) k : ℕ) = (creatorPos rest j : ℕ) + 1 := by
  have hlist := creatorPositions_cons_cre B rest hB
  rw [creatorPos_val_eq_getElem]
  have hkpos : (k : ℕ) < (creatorPositions (B :: rest)).length := by
    rw [length_creatorPositions (B :: rest)]; exact k.isLt
  have h2 : (k : ℕ) < (0 :: (creatorPositions rest).map Fin.succ).length := by
    rw [← hlist]; exact hkpos
  have hEq := getElem_of_eq hlist hkpos h2
  rw [hEq]
  rw [creatorPos_val_eq_getElem]
  have hjpos : (j : ℕ) < (creatorPositions rest).length := by
    rw [length_creatorPositions rest]; exact j.isLt
  simp [hk, List.getElem_cons_succ, List.getElem_map, hjpos]

lemma creatorPos_val_cons_ann (B : Gen ι) (rest : List (Gen ι))
    (hB : B.isCre = false) (k : Fin ((B :: rest).filter (fun g => g.isCre)).length) :
    (creatorPos (B :: rest) k : ℕ) =
      (creatorPos rest (Fin.cast (by
        rw [List.filter_cons_of_neg (by simp [hB])]) k) : ℕ) + 1 := by
  have hlen : ((B :: rest).filter (fun g => g.isCre)).length =
      (rest.filter (fun g => g.isCre)).length := by
    rw [List.filter_cons_of_neg (by simp [hB])]
  let k' : Fin (rest.filter (fun g => g.isCre)).length := Fin.cast hlen k
  have hkval : (k' : ℕ) = (k : ℕ) := by simp [k', hlen]
  have hlist := creatorPositions_cons_ann B rest hB
  change (creatorPos (B :: rest) k : ℕ) = (creatorPos rest k' : ℕ) + 1
  rw [creatorPos_val_eq_getElem (w := B :: rest) (k := k)]
  rw [creatorPos_val_eq_getElem (w := rest) (k := k')]
  have hkpos : (k : ℕ) < (creatorPositions (B :: rest)).length := by
    rw [length_creatorPositions (B :: rest)]; exact k.isLt
  have h2 : (k : ℕ) < ((creatorPositions rest).map Fin.succ).length := by
    rw [← hlist]; exact hkpos
  have hEq := getElem_of_eq hlist hkpos h2
  rw [hEq]
  have hk'pos : (k : ℕ) < (creatorPositions rest).length := by
    rw [length_creatorPositions rest]
    exact (Fin.cast hlen k).isLt
  simp [hkval, List.getElem_map, hk'pos, k']

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma filter_cre_cons_cre_length (B : Gen ι) (rest : List (Gen ι)) (hB : B.isCre = true) :
    ((B :: rest).filter (fun g => g.isCre)).length =
      (rest.filter (fun g => g.isCre)).length + 1 := by
  rw [List.filter_cons_of_pos hB]
  simp

lemma creatorRank_creatorPos (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    creatorRank w (creatorPos w k) = k := by
  induction w with
  | nil => exact Fin.elim0 k
  | cons B rest ih =>
    by_cases hB : B.isCre = true
    · let hlen := filter_cre_cons_cre_length B rest hB
      let k' : Fin ((rest.filter (fun g => g.isCre)).length + 1) := Fin.cast hlen k
      rcases Fin.eq_zero_or_eq_succ k' with hk' | ⟨j, hk'⟩
      · have hkval : (k : ℕ) = 0 := by
          have := congrArg Fin.val hk'
          simpa [k', hlen] using this
        rw [creatorRank, creatorPos_val_cons_cre_zero B rest hB k hkval]
        simp [hkval]
      · have hkval : (k : ℕ) = (j : ℕ) + 1 := by
          have := congrArg Fin.val hk'
          simpa [k', hlen] using this
        rw [creatorRank]
        rw [creatorPos_val_cons_cre_succ B rest hB k j hkval]
        simp only [List.take_succ_cons, List.filter_cons, hB, ↓reduceIte, List.length_cons]
        change creatorRank rest (creatorPos rest j) + 1 = (k : ℕ)
        rw [ih j]
        omega
    · have hB' : B.isCre = false := by simpa using hB
      have hlen : ((B :: rest).filter (fun g => g.isCre)).length =
          (rest.filter (fun g => g.isCre)).length := by
        rw [List.filter_cons_of_neg (by simp [hB'])]
      let k' : Fin (rest.filter (fun g => g.isCre)).length := Fin.cast hlen k
      have hkval : (k' : ℕ) = (k : ℕ) := by simp [k', hlen]
      have hposval : (creatorPos (B :: rest) k : ℕ) = (creatorPos rest k' : ℕ) + 1 := by
        have h := creatorPos_val_cons_ann B rest hB' k
        simpa [k', hlen] using h
      rw [creatorRank, hposval]
      simp only [List.take_succ_cons, List.filter_cons, hB', Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      change creatorRank rest (creatorPos rest k') = (k : ℕ)
      rw [ih k']
      exact hkval.symm

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma length_filter_cre_add_ann (l : List (Gen ι)) :
    (l.filter (fun g => g.isCre)).length + (l.filter (fun g => g.isAnn)).length = l.length := by
  induction l with
  | nil => simp
  | cons B rest ih =>
    cases B with
    | cre i =>
      have h1 : (List.filter (fun g : Gen ι => g.isCre) (Gen.cre i :: rest)).length =
          (List.filter (fun g : Gen ι => g.isCre) rest).length + 1 := by
        rw [List.filter_cons_of_pos (by simp [Gen.isCre])]; simp
      have h2 : (List.filter (fun g : Gen ι => g.isAnn) (Gen.cre i :: rest)).length =
          (List.filter (fun g : Gen ι => g.isAnn) rest).length := by
        rw [List.filter_cons_of_neg (by simp [Gen.isCre, Gen.isAnn])]
      rw [h1, h2]
      simp only [List.length_cons]
      omega
    | ann i =>
      have h1 : (List.filter (fun g : Gen ι => g.isCre) (Gen.ann i :: rest)).length =
          (List.filter (fun g : Gen ι => g.isCre) rest).length := by
        rw [List.filter_cons_of_neg (by simp [Gen.isCre, Gen.isAnn])]
      have h2 : (List.filter (fun g : Gen ι => g.isAnn) (Gen.ann i :: rest)).length =
          (List.filter (fun g : Gen ι => g.isAnn) rest).length + 1 := by
        rw [List.filter_cons_of_pos (by simp [Gen.isAnn])]; simp
      rw [h1, h2]
      simp only [List.length_cons]
      omega

lemma creatorRank_add_annBefore (w : List (Gen ι)) (j : Fin w.length) :
    creatorRank w j + annBefore w j = j := by
  unfold creatorRank annBefore
  rw [length_filter_cre_add_ann (w.take (j : ℕ))]
  rw [List.length_take]
  exact min_eq_left (Nat.le_of_lt j.isLt)

lemma normalSign_eraseIdx_cre (w : List (Gen ι)) (j : Fin w.length)
    (hj : (w.get j).isCre = true) :
    normalSign w = (-1 : ℂ) ^ annBefore w j * normalSign (w.eraseIdx (j : ℕ)) := by
  unfold normalSign
  rw [invCount_eraseIdx_cre w j hj, pow_add, mul_comm]

lemma normalSign_creatorPos_mul (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    normalSign w * (-1 : ℂ) ^ (k : ℕ) =
      (-1 : ℂ) ^ (creatorPos w k : ℕ) * normalSign (w.eraseIdx (creatorPos w k : ℕ)) := by
  have hj : (w.get (creatorPos w k)).isCre = true := by
    rw [get_creatorPos]
    exact (List.mem_filter.mp (List.get_mem _ k)).2
  rw [normalSign_eraseIdx_cre w (creatorPos w k) hj]
  have hsum := creatorRank_add_annBefore w (creatorPos w k)
  rw [creatorRank_creatorPos w k] at hsum
  have hann : annBefore w (creatorPos w k) = (creatorPos w k : ℕ) - (k : ℕ) := by
    omega
  rw [hann]
  have hk_le : (k : ℕ) ≤ (creatorPos w k : ℕ) := by omega
  calc
    (-1 : ℂ) ^ ((creatorPos w k : ℕ) - (k : ℕ)) *
        normalSign (w.eraseIdx (creatorPos w k : ℕ)) * (-1 : ℂ) ^ (k : ℕ)
        = ((-1 : ℂ) ^ ((creatorPos w k : ℕ) - (k : ℕ)) * (-1 : ℂ) ^ (k : ℕ)) *
            normalSign (w.eraseIdx (creatorPos w k : ℕ)) := by ring
    _ = (-1 : ℂ) ^ (((creatorPos w k : ℕ) - (k : ℕ)) + (k : ℕ)) *
            normalSign (w.eraseIdx (creatorPos w k : ℕ)) := by rw [← pow_add]
    _ = (-1 : ℂ) ^ (creatorPos w k : ℕ) *
            normalSign (w.eraseIdx (creatorPos w k : ℕ)) := by
          rw [Nat.sub_add_cancel hk_le]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]

lemma normalWord_eraseIdx_creatorPos (w : List (Gen ι))
    (k : Fin (w.filter (fun g => g.isCre)).length) :
    normalWord (w.eraseIdx (creatorPos w k : ℕ)) =
      (w.filter (fun g => g.isCre)).eraseIdx k ++ w.filter (fun g => g.isAnn) := by
  have hj : (w.get (creatorPos w k)).isCre = true := by
    rw [get_creatorPos]
    exact (List.mem_filter.mp (List.get_mem _ k)).2
  unfold normalWord
  rw [filter_cre_eraseIdx_cre w (creatorPos w k) hj, creatorRank_creatorPos w k]
  rw [filter_ann_eraseIdx_cre w (creatorPos w k) hj]

end WICK
