import Proofs.Sign
import Proofs.Insertion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

/-- The word of unpaired operators of a matching, in the original order. -/
noncomputable def unpairedWord (w : List (Gen ι)) (m : Matching w.length) : List (Gen ι) :=
  (Matching.unpairedPositions m).map (fun i => w.get i)

/-- The product of the elementary contractions over all pairs of a matching. -/
noncomputable def contractionProduct (w : List (Gen ι)) (m : Matching w.length) : ℂ :=
  ∏ i : Fin w.length,
    match m.partner i with
    | none => (1 : ℂ)
    | some j => if i < j then contraction (w.get i) (w.get j) else 1

/-- The Wick term attached to a matching: sign times contractions times the
normal-ordered product of the unpaired operators. -/
noncomputable def wickTerm (w : List (Gen ι)) (m : Matching w.length) : A :=
  algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct w m) *
    normalOrderedProduct (unpairedWord w m)

/-- The sum of all Wick terms over all partial matchings. -/
noncomputable def wickSum (w : List (Gen ι)) : A :=
  ∑ m : Matching w.length, wickTerm w m

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma unpairedPositions_addUnpaired_zero (m : Matching n) :
    Matching.unpairedPositions (addUnpaired m 0) =
      0 :: (Matching.unpairedPositions m).map Fin.succ := by
  have h0 : (addUnpaired m 0).partner 0 = none := by simp
  have hsucc : ∀ i : Fin n, (addUnpaired m 0).partner i.succ = (m.partner i).map Fin.succ := by
    intro i
    simpa using Matching.addUnpaired_partner_succAbove m 0 i
  unfold Matching.unpairedPositions
  rw [List.finRange_succ]
  rw [List.filter_cons_of_pos (p := fun i => ((addUnpaired m 0).partner i).isNone)
    (by simp [h0])]
  rw [List.filter_map]
  simp only [Function.comp_def]
  have hfilt : List.filter (fun i : Fin n => ((addUnpaired m 0).partner i.succ).isNone)
      (List.finRange n) =
      List.filter (fun i : Fin n => (m.partner i).isNone) (List.finRange n) := by
    refine List.filter_congr ?_
    intro i _
    simp [hsucc i, Option.isNone_map]
  rw [hfilt]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma unpairedPositions_insertPairAtZero (m : Matching n) (r : Fin n)
    (hr : m.partner r = none) :
    Matching.unpairedPositions (Matching.insertPairAtZero m r hr) =
      ((Matching.unpairedPositions m).filter (fun i => i ≠ r)).map Fin.succ := by
  have h0 : (Matching.insertPairAtZero m r hr).partner 0 = some r.succ := by simp
  have hsucc_r : (Matching.insertPairAtZero m r hr).partner r.succ = some 0 := by simp
  have hsucc_ne : ∀ i : Fin n, i ≠ r →
      (Matching.insertPairAtZero m r hr).partner i.succ = (m.partner i).map Fin.succ := by
    intro i hi
    simpa using Matching.insertPairAtZero_partner_succ_of_ne m r i hr hi
  unfold Matching.unpairedPositions
  rw [List.finRange_succ]
  rw [List.filter_cons_of_neg (p := fun i => ((Matching.insertPairAtZero m r hr).partner i).isNone)
    (by simp [h0])]
  rw [List.filter_map]
  simp only [Function.comp_def]
  refine congrArg (List.map Fin.succ) ?_
  rw [List.filter_filter]
  refine List.filter_congr ?_
  intro i _
  by_cases h : i = r
  · subst h
    simp [hsucc_r]
  · have hne : decide (i ≠ r) = true := by simp [h]
    simp only [hsucc_ne i h, Option.isNone_map, hne, Bool.true_and]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma idxOf?_eq_some_idxOf {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α)
    (h : a ∈ l) : l.idxOf? a = some (l.idxOf a) := by
  have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr h
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hlt, List.getElem_idxOf hlt, ?_⟩
  intro j hj
  have hfind : l.findIdx (fun x => x == a) = l.idxOf a := rfl
  have hres := (List.findIdx_eq (p := fun x => x == a) (xs := l) (i := l.idxOf a) hlt).mp hfind
  have hfalse : (l[j]'(Nat.lt_trans hj hlt) == a) = false := hres.2 j hj
  simpa using hfalse

lemma erase_eq_eraseIdx_idxOf {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α)
    (h : a ∈ l) : l.erase a = l.eraseIdx (l.idxOf a) := by
  rw [List.erase_eq_eraseIdx, idxOf?_eq_some_idxOf l a h]

lemma nodup_filter_ne_eq_erase {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List α) (a : α)
    (hl : l.Nodup) : l.filter (fun x => decide (x ≠ a)) = l.erase a := by
  rw [hl.erase_eq_filter]
  refine List.filter_congr ?_
  intro x _
  by_cases h : x = a
  · subst h
    simp
  · have hb : (x != a) = true := bne_iff_ne.mpr h
    simp [h, hb]

lemma unpairedWord_addUnpaired_zero (A : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) :
    unpairedWord (A :: rest) (addUnpaired m 0) = A :: unpairedWord rest m := by
  unfold unpairedWord
  rw [unpairedPositions_addUnpaired_zero m]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.get_cons_zero]
  congr 1

lemma unpairedWord_insertPairAtZero (A : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) (r : Fin rest.length) (hr : m.partner r = none) :
    unpairedWord (A :: rest) (Matching.insertPairAtZero m r hr) =
      (unpairedWord rest m).eraseIdx (Matching.unpairedBefore m r) := by
  have hmem : r ∈ Matching.unpairedPositions m :=
    (Matching.mem_unpairedPositions m r).mpr hr
  have hnd := Matching.nodup_unpairedPositions m
  have herase : (Matching.unpairedPositions m).filter (fun i => i ≠ r) =
      (Matching.unpairedPositions m).eraseIdx (Matching.unpairedBefore m r) := by
    rw [nodup_filter_ne_eq_erase _ r hnd]
    rw [Matching.unpairedBefore]
    rw [erase_eq_eraseIdx_idxOf _ r hmem]
  unfold unpairedWord
  rw [unpairedPositions_insertPairAtZero m r hr]
  rw [List.map_map]
  have hcompose : (fun i : Fin rest.length => (A :: rest).get i.succ) =
      (fun i => rest.get i) := by
    funext i
    exact get_cons_succ_fin A rest i
  simp only [Function.comp_def, hcompose]
  rw [herase]
  rw [← List.eraseIdx_map]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma addUnpaired_zero_partner_succ (m : Matching n) (i : Fin n) :
    (addUnpaired m 0).partner i.succ = (m.partner i).map Fin.succ := by
  simpa using Matching.addUnpaired_partner_succAbove m 0 i

lemma contractionProduct_addUnpaired_zero (A : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) :
    contractionProduct (A :: rest) (addUnpaired m 0) = contractionProduct rest m := by
  unfold contractionProduct
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  simp only [Matching.addUnpaired_partner_self, List.get_cons_zero, one_mul]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [addUnpaired_zero_partner_succ]
  simp only [Fin.zero_succAbove, get_cons_succ_fin]
  cases hm : m.partner i with
  | none => simp [hm]
  | some j =>
    simp [hm, Fin.succ_lt_succ_iff]

lemma contractionProduct_insertPairAtZero (A : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) (r : Fin rest.length) (hr : m.partner r = none) :
    contractionProduct (A :: rest) (Matching.insertPairAtZero m r hr) =
      contraction A (rest.get r) * contractionProduct rest m := by
  unfold contractionProduct
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  simp only [Matching.insertPairAtZero_partner_zero, get_cons_succ_fin, Fin.succ_pos,
    ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hir : i = r
  · subst hir
    simp [Matching.insertPairAtZero_partner_succ, hr]
  · rw [Matching.insertPairAtZero_partner_succ_of_ne m r i hr hir]
    cases hm : m.partner i with
    | none => simp [hm]
    | some j =>
      simp [hm, Fin.succ_lt_succ_iff]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma matchingSign_insertPairAtZero_complex (m : Matching n) (r : Fin n)
    (hr : m.partner r = none) :
    (Matching.matchingSign (Matching.insertPairAtZero m r hr) : ℂ) =
      (-1 : ℂ) ^ (Matching.unpairedBefore m r) * (Matching.matchingSign m : ℂ) := by
  have h := Matching.matchingSign_insertPairAtZero m r hr
  rw [h]
  push_cast
  ring

lemma wickTerm_addUnpaired_zero (g : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) :
    wickTerm (g :: rest) (addUnpaired m 0) =
      algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
        normalOrderedProduct (g :: unpairedWord rest m) := by
  unfold wickTerm
  rw [Matching.matchingSign_addUnpaired_zero m, contractionProduct_addUnpaired_zero g rest m,
    unpairedWord_addUnpaired_zero g rest m]

lemma wickTerm_insertPairAtZero (g : Gen ι) (rest : List (Gen ι))
    (m : Matching rest.length) (r : Fin rest.length) (hr : m.partner r = none) :
    wickTerm (g :: rest) (Matching.insertPairAtZero m r hr) =
      algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
        (algebraMap ℂ A (((-1 : ℂ) ^ (Matching.unpairedBefore m r)) *
            contraction g (rest.get r)) *
          normalOrderedProduct ((unpairedWord rest m).eraseIdx (Matching.unpairedBefore m r))) := by
  unfold wickTerm
  rw [matchingSign_insertPairAtZero_complex m r hr,
    contractionProduct_insertPairAtZero g rest m r hr,
    unpairedWord_insertPairAtZero g rest m r hr]
  conv_rhs => rw [← mul_assoc, ← map_mul]
  congr 1
  ring

end WICK

namespace WICK
variable {M : Type*} [AddCommMonoid M]

lemma sum_subtype_eq_sum_ite {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : {x // p x} → M) :
    (∑ x : {x // p x}, f x) =
      ∑ x : α, if h : p x then f ⟨x, h⟩ else 0 := by
  let g : α → M := fun x => if h : p x then f ⟨x, h⟩ else 0
  have h1 : (∑ x ∈ Finset.univ.filter p, g x) = ∑ x : {x // p x}, f x := by
    rw [Finset.sum_subtype (p := p) (s := Finset.univ.filter p) (by intro x; simp) g]
    refine Finset.sum_congr rfl ?_
    intro x _
    simp [g, x.2]
  have h2 : (∑ x ∈ Finset.univ.filter p, g x) =
      ∑ x : α, if h : p x then f ⟨x, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases h : p x <;> simp [g, h]
  rw [← h1, h2]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma sum_matching_succ (F : Matching (n + 1) → A) :
    (∑ m : Matching (n + 1), F m) =
      (∑ m : Matching n, F (addUnpaired m 0)) +
      (∑ m : Matching n, ∑ r : Fin n,
        if h : m.partner r = none then F (Matching.insertPairAtZero m r h) else 0) := by
  rw [← Fintype.sum_equiv (Matching.splitEquiv n)
    (fun x : Matching.SplitMatching n => F (Matching.splitEquiv n x)) F (fun x => rfl)]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ a₁ : Matching n, F (Matching.splitEquiv n (Sum.inl a₁))) =
      ∑ m : Matching n, F (addUnpaired m 0) := by
    refine Finset.sum_congr rfl ?_
    intro m _
    rfl
  rw [hleft]
  congr 1
  rw [sum_subtype_eq_sum_ite (fun x : Matching n × Fin n => x.1.partner x.2 = none)
    (fun x => F (Matching.splitEquiv n (Sum.inr x)))]
  rw [Fintype.sum_prod_type]
  rfl

end WICK

namespace WICK
variable {M : Type*} [AddCommMonoid M]

lemma sum_unpairedPositions {n : ℕ} (m : Matching n) (H : Fin n → M) :
    (∑ j : Fin (Matching.unpairedPositions m).length,
        H ((Matching.unpairedPositions m).get j)) =
      ∑ r : Fin n, if h : m.partner r = none then H r else 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun r => m.partner r = none)
  have hs : ∀ r, r ∈ s ↔ m.partner r = none := by intro r; simp [s]
  have hRHS : (∑ r : Fin n, if h : m.partner r = none then H r else 0) =
      ∑ r ∈ s, H r := by
    have hite : (∑ r : Fin n, if h : m.partner r = none then H r else 0) =
        (∑ r : Fin n, if m.partner r = none then H r else 0) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases h : m.partner r = none <;> simp [h]
    rw [hite]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun r => m.partner r = none) (f := H)]
  rw [hRHS]
  refine Finset.sum_bij (fun j _ => (Matching.unpairedPositions m).get j) ?_ ?_ ?_ ?_
  · intro j _
    exact (hs _).mpr ((Matching.mem_unpairedPositions m _).mp (List.get_mem _ j))
  · intro j₁ _ j₂ _ h
    exact (Matching.nodup_unpairedPositions m).get_inj_iff.mp h
  · intro r hr
    have hr' : r ∈ Matching.unpairedPositions m :=
      (Matching.mem_unpairedPositions m r).mpr ((hs r).mp hr)
    rcases (List.mem_iff_get.mp hr') with ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ j, hj⟩
  · intro j _
    rfl

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma nodup_idxOf_get {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (hl : l.Nodup)
    (j : Fin l.length) : l.idxOf (l.get j) = (j : ℕ) := by
  have hmem : l.get j ∈ l := List.get_mem l j
  have hlt : l.idxOf (l.get j) < l.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : l.get ⟨l.idxOf (l.get j), hlt⟩ = l.get j := List.idxOf_get hlt
  have heq : (⟨l.idxOf (l.get j), hlt⟩ : Fin l.length) = j := hl.get_inj_iff.mp hget
  exact congrArg Fin.val heq

lemma unpairedBefore_get (m : Matching n) (j : Fin (Matching.unpairedPositions m).length) :
    Matching.unpairedBefore m ((Matching.unpairedPositions m).get j) = (j : ℕ) := by
  unfold Matching.unpairedBefore
  exact nodup_idxOf_get _ (Matching.nodup_unpairedPositions m) j

lemma genOp_mul_wickTerm (g : Gen ι) (rest : List (Gen ι)) (m : Matching rest.length) :
    genOp (A := A) g * wickTerm rest m =
      algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
        normalOrderedProduct (g :: unpairedWord rest m) +
      ∑ j : Fin (unpairedWord rest m).length,
        algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
          (algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
              contraction g ((unpairedWord rest m).get j)) *
            normalOrderedProduct ((unpairedWord rest m).eraseIdx (j : ℕ))) := by
  unfold wickTerm
  rw [genOp_mul_algebraMap_mul, genOp_mul_normalOrderedProduct, mul_add, Finset.mul_sum]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

lemma list_get_map {α β : Type*} (f : α → β) (l : List α)
    (j : Fin (l.map f).length) :
    (l.map f).get j = f (l.get ⟨(j : ℕ), by simpa using j.isLt⟩) := by
  simp [List.get_eq_getElem, List.getElem_map]

lemma unpairedWord_get (w : List (Gen ι)) (m : Matching w.length)
    (j : Fin (unpairedWord w m).length) :
    (unpairedWord w m).get j =
      w.get ((Matching.unpairedPositions m).get ⟨(j : ℕ), by
        simpa [unpairedWord] using j.isLt⟩) := by
  exact list_get_map (fun i : Fin w.length => w.get i) (Matching.unpairedPositions m) j

lemma matching_zero_unique (m : Matching 0) : m = emptyMatching 0 := by
  apply Matching.ext
  funext i
  exact Fin.elim0 i

theorem wick_identity_proof (w : List (Gen ι)) :
    wordOp (A := A) w = wickSum w := by
  induction w with
  | nil =>
    rw [wordOp_nil, wickSum]
    have huniv : (Finset.univ : Finset (Matching 0)) = {emptyMatching 0} := by
      apply Finset.ext
      intro m
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact matching_zero_unique m
    rw [huniv]
    simp [wickTerm, unpairedWord, contractionProduct, normalOrderedProduct, normalSign,
      normalWord, wordOp, invCount, Matching.matchingSign, Matching.signAux,
      emptyMatching, Matching.unpairedPositions]
  | cons g rest ih =>
    rw [wordOp_cons, ih]
    unfold wickSum
    rw [Finset.mul_sum]
    simp_rw [genOp_mul_wickTerm]
    rw [Finset.sum_add_distrib]
    have hsucc :
        (∑ m : Matching (g :: rest).length, wickTerm (A := A) (g :: rest) m) =
          (∑ m : Matching rest.length, wickTerm (A := A) (g :: rest) (addUnpaired m 0)) +
          (∑ m : Matching rest.length, ∑ r : Fin rest.length,
            if h : m.partner r = none then
              wickTerm (A := A) (g :: rest) (Matching.insertPairAtZero m r h)
            else 0) := by
      simpa using (sum_matching_succ (A := A) (n := rest.length)
        (F := fun M => wickTerm (A := A) (g :: rest) M))
    rw [hsucc]
    have hnormal :
        (∑ m : Matching rest.length,
          algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
            normalOrderedProduct (g :: unpairedWord rest m)) =
        ∑ m : Matching rest.length, wickTerm (g :: rest) (addUnpaired m 0) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      exact (wickTerm_addUnpaired_zero (A := A) g rest m).symm
    have hcontract :
        (∑ m : Matching rest.length,
          ∑ j : Fin (unpairedWord rest m).length,
            algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
              (algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
                  contraction g ((unpairedWord rest m).get j)) *
                normalOrderedProduct ((unpairedWord rest m).eraseIdx (j : ℕ)))) =
        ∑ m : Matching rest.length,
          ∑ r : Fin rest.length,
            if h : m.partner r = none then
              wickTerm (g :: rest) (Matching.insertPairAtZero m r h)
            else 0 := by
      refine Finset.sum_congr rfl ?_
      intro m _
      let H : Fin rest.length → A := fun r =>
        algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
          (algebraMap ℂ A (((-1 : ℂ) ^ (Matching.unpairedBefore m r)) *
              contraction g (rest.get r)) *
            normalOrderedProduct ((unpairedWord rest m).eraseIdx (Matching.unpairedBefore m r)))
      have hRHS :
          (∑ r : Fin rest.length,
            if h : m.partner r = none then
              wickTerm (g :: rest) (Matching.insertPairAtZero m r h)
            else 0) =
          ∑ r : Fin rest.length,
            if h : m.partner r = none then H r else 0 := by
        refine Finset.sum_congr rfl ?_
        intro r _
        by_cases h : m.partner r = none
        · rw [dif_pos h, dif_pos h, wickTerm_insertPairAtZero (A := A) g rest m r h]
        · rw [dif_neg h, dif_neg h]
      have hsumPos := sum_unpairedPositions (M := A) m H
      have hlen : (unpairedWord rest m).length = (Matching.unpairedPositions m).length := by
        simp [unpairedWord]
      let e : Fin (unpairedWord rest m).length ≃ Fin (Matching.unpairedPositions m).length :=
        finCongr hlen
      have hpoint1 :
          (∑ j : Fin (unpairedWord rest m).length,
            algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
              (algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
                  contraction g ((unpairedWord rest m).get j)) *
                normalOrderedProduct ((unpairedWord rest m).eraseIdx (j : ℕ)))) =
          ∑ j : Fin (unpairedWord rest m).length,
            H ((Matching.unpairedPositions m).get (e j)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        have hb := unpairedBefore_get (n := rest.length) m (e j)
        have hb' : Matching.unpairedBefore m ((Matching.unpairedPositions m).get (e j)) =
            (j : ℕ) := by
          rw [hb]
          exact finCongr_apply_coe hlen j
        have hidx : e j = (⟨(j : ℕ), by simpa [unpairedWord] using j.isLt⟩ :
            Fin (Matching.unpairedPositions m).length) := by
          apply Fin.ext
          dsimp [e]
        have hget : rest.get ((Matching.unpairedPositions m).get (e j)) =
            (unpairedWord rest m).get j := by
          rw [hidx]
          exact (unpairedWord_get rest m j).symm
        dsimp [H]
        simp only [List.get_eq_getElem] at hb' hget
        rw [hb', hget]
      have hpoint2 :
          (∑ j : Fin (unpairedWord rest m).length,
            H ((Matching.unpairedPositions m).get (e j))) =
          ∑ k : Fin (Matching.unpairedPositions m).length,
            H ((Matching.unpairedPositions m).get k) := by
        exact Fintype.sum_equiv e
          (fun j : Fin (unpairedWord rest m).length =>
            H ((Matching.unpairedPositions m).get (e j)))
          (fun k : Fin (Matching.unpairedPositions m).length =>
            H ((Matching.unpairedPositions m).get k))
          (fun j => rfl)
      have hpoint :
          (∑ j : Fin (unpairedWord rest m).length,
            algebraMap ℂ A ((Matching.matchingSign m : ℂ) * contractionProduct rest m) *
              (algebraMap ℂ A (((-1 : ℂ) ^ (j : ℕ)) *
                  contraction g ((unpairedWord rest m).get j)) *
                normalOrderedProduct ((unpairedWord rest m).eraseIdx (j : ℕ)))) =
          ∑ r : Fin rest.length, if h : m.partner r = none then H r else 0 := by
        rw [hpoint1, hpoint2, hsumPos]
      rw [hRHS]
      exact hpoint
    rw [hnormal, hcontract]


end WICK

