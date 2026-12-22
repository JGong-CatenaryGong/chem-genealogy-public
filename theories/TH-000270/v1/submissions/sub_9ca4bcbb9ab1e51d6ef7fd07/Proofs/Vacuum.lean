import Proofs.Wick

open Classical

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A] [FermionVacuum ι A]

lemma expect_algebraMap_mul (c : ℂ) (x : A) :
    FermionVacuum.expect ι (algebraMap ℂ A c * x) = c * FermionVacuum.expect ι x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma wordOp_append_ann (l : List (Gen ι)) (g : Gen ι) :
    wordOp (A := A) (l ++ [g]) = wordOp (A := A) l * genOp (A := A) g := by
  rw [wordOp_append]
  simp

lemma expect_wordOp_ann_only_zero (as : List (Gen ι))
    (hann : ∀ g ∈ as, g.isAnn = true) (hne : as ≠ []) :
    FermionVacuum.expect ι (wordOp (A := A) as) = 0 := by
  induction as using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton as' g ih =>
    have hg_ann : g.isAnn = true := hann g (by simp)
    cases g with
    | cre i => simp [Gen.isAnn] at hg_ann
    | ann i =>
      rw [wordOp_append_ann]
      simp only [genOp]
      exact FermionVacuum.expect_mul_ann i (wordOp (A := A) as')

lemma expect_wordOp_creators_anns_zero (cs as : List (Gen ι))
    (hcs : ∀ g ∈ cs, g.isCre = true) (hne : cs ≠ []) :
    FermionVacuum.expect ι (wordOp (A := A) (cs ++ as)) = 0 := by
  cases cs with
  | nil => exact (hne rfl).elim
  | cons g cs' =>
    have hg_cre : g.isCre = true := hcs g (by simp)
    cases g with
    | ann i => simp [Gen.isCre] at hg_cre
    | cre i =>
      change FermionVacuum.expect ι (wordOp (A := A) (Gen.cre i :: (cs' ++ as))) = 0
      rw [wordOp_cons]
      simp only [genOp]
      exact FermionVacuum.expect_cre_mul i (wordOp (A := A) (cs' ++ as))

lemma expect_normalWord_zero (w : List (Gen ι)) (hne : normalWord w ≠ []) :
    FermionVacuum.expect ι (wordOp (A := A) (normalWord w)) = 0 := by
  unfold normalWord
  by_cases hcs : (w.filter (fun g => g.isCre)) = []
  · rw [hcs]
    simp only [List.nil_append]
    have has_ne : (w.filter (fun g => g.isAnn)) ≠ [] := by
      intro has
      apply hne
      simp [normalWord, hcs, has]
    exact expect_wordOp_ann_only_zero _ (fun g hg => (List.mem_filter.mp hg).2) has_ne
  · exact expect_wordOp_creators_anns_zero _ _
      (fun g hg => (List.mem_filter.mp hg).2) hcs

lemma expect_normalOrderedProduct_zero (w : List (Gen ι)) (hne : normalWord w ≠ []) :
    FermionVacuum.expect ι (normalOrderedProduct (A := A) w) = 0 := by
  rw [normalOrderedProduct, expect_algebraMap_mul, expect_normalWord_zero w hne, mul_zero]

lemma expect_ann_cre (i j : ι) :
    FermionVacuum.expect ι (FermionCAR.ann (A := A) i * FermionCAR.cre (A := A) j) = kronDelta i j := by
  have hc : FermionVacuum.expect ι (FermionCAR.cre (A := A) j * FermionCAR.ann (A := A) i) = 0 :=
    FermionVacuum.expect_cre_mul j (FermionCAR.ann (A := A) i)
  have hsum : FermionVacuum.expect ι (FermionCAR.ann (A := A) i * FermionCAR.cre (A := A) j) +
      FermionVacuum.expect ι (FermionCAR.cre (A := A) j * FermionCAR.ann (A := A) i) =
      FermionVacuum.expect ι (algebraMap ℂ A (kronDelta i j)) := by
    rw [← map_add, FermionCAR.ann_cre i j]
  rw [hc, add_zero] at hsum
  have he : FermionVacuum.expect ι (algebraMap ℂ A (kronDelta i j)) = kronDelta i j := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, FermionVacuum.expect_one,
      smul_eq_mul, mul_one]
  rw [hsum, he]

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A] [FermionVacuum ι A]

lemma expect_algebraMap (c : ℂ) :
    FermionVacuum.expect ι (algebraMap ℂ A c) = c := by
  have h : algebraMap ℂ A c = c • (1 : A) := Algebra.algebraMap_eq_smul_one c
  rw [h, map_smul, FermionVacuum.expect_one, smul_eq_mul, mul_one]

lemma normalWord_ne_nil (w : List (Gen ι)) (h : w ≠ []) : normalWord w ≠ [] := by
  intro hn
  apply h
  have hlen : w.length = 0 := by
    have h1 : (normalWord w).length = w.length := by
      rw [normalWord, List.length_append, length_filter_cre_add_ann]
    rw [hn] at h1
    simpa using h1.symm
  exact List.eq_nil_of_length_eq_zero hlen

lemma unpairedWord_nil_iff_isPerfect (w : List (Gen ι)) (m : Matching w.length) :
    unpairedWord w m = [] ↔ m.IsPerfect := by
  unfold unpairedWord Matching.IsPerfect
  rw [List.map_eq_nil_iff, Matching.unpairedPositions, List.filter_eq_nil_iff]
  constructor
  · intro h i
    have hnot : ¬ (m.partner i).isNone = true := h i (List.mem_finRange i)
    cases hpi : m.partner i with
    | none => simp [hpi] at hnot
    | some j => simp [hpi]
  · intro h i _
    have hsome : (m.partner i).isSome = true := h i
    cases hpi : m.partner i with
    | none => simp [hpi] at hsome
    | some j => simp [hpi]

lemma vacuum_wick_proof (w : List (Gen ι)) :
    FermionVacuum.expect ι (wordOp (A := A) w) =
      ∑ M : Matching w.length,
        if M.IsPerfect then (Matching.matchingSign M : ℂ) * contractionProduct w M else 0 := by
  rw [wick_identity_proof]
  rw [wickSum]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro M _
  by_cases hp : M.IsPerfect
  · have hU : unpairedWord w M = [] := (unpairedWord_nil_iff_isPerfect w M).mpr hp
    have hN : normalOrderedProduct (A := A) (unpairedWord w M) = 1 := by
      rw [hU]
      simp [normalOrderedProduct, normalSign, invCount, normalWord, wordOp]
    rw [if_pos hp, wickTerm, hN, mul_one, expect_algebraMap]
  · have hU : unpairedWord w M ≠ [] := by
      intro h
      exact hp ((unpairedWord_nil_iff_isPerfect w M).mp h)
    have hN0 : FermionVacuum.expect ι
        (normalOrderedProduct (A := A) (unpairedWord w M)) = 0 := by
      apply expect_normalOrderedProduct_zero
      exact normalWord_ne_nil _ hU
    rw [if_neg hp, wickTerm, expect_algebraMap_mul, hN0, mul_zero]

end WICK

namespace WICK

lemma even_of_isPerfect {n : ℕ} (M : Matching n) (hM : M.IsPerfect) : Even n := by
  classical
  let f : Fin n → Fin n := fun i => (M.partner i).get (hM i)
  have hf : ∀ i, M.partner i = some (f i) := fun i => (Option.some_get (hM i)).symm
  have hf_inv : Function.Involutive f := by
    intro i
    have hsymm : M.partner (f i) = some i := M.symm i (f i) (hf i)
    have h2 : M.partner (f i) = some (f (f i)) := hf (f i)
    have hsome : some i = some (f (f i)) := hsymm.symm.trans h2
    exact (Option.some.inj hsome).symm
  have hf_ne : ∀ i, f i ≠ i := by
    intro i h
    have hself : M.partner i = some i := by rw [hf i, h]
    exact M.ne_self i hself
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, M.partner i = some j ∧ i < j)
  let L : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, M.partner i = some j ∧ j < i)
  have hS_card : S.card = L.card := by
    refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hij⟩
      have hfj : f i = j := by
        rw [hf i] at hj
        exact Option.some.inj hj
      have hlt : i < f i := by rw [hfj]; exact hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨i, M.symm i (f i) (hf i), hlt⟩
    · intro i₁ _ i₂ _ h
      have h' := congrArg f h
      rwa [hf_inv i₁, hf_inv i₂] at h'
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨k, hk, hkj⟩
      have hfj : f j = k := by
        rw [hf j] at hk
        exact Option.some.inj hk
      have hlt : f j < j := by rw [hfj]; exact hkj
      have hmem : f j ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨j, M.symm j (f j) (hf j), hlt⟩
      exact ⟨f j, hmem, hf_inv j⟩
  have hdisj : Disjoint S L := by
    refine Finset.disjoint_left.mpr ?_
    intro i hiS hiL
    rcases (Finset.mem_filter.mp hiS).2 with ⟨j, hj, hij⟩
    rcases (Finset.mem_filter.mp hiL).2 with ⟨k, hk, hki⟩
    have hjk : j = k := by
      rw [hj] at hk
      exact Option.some.inj hk
    omega
  have hunion : S ∪ L = Finset.univ := by
    refine Finset.ext ?_
    intro i
    constructor
    · intro _; simp
    · intro _
      rcases Option.isSome_iff_exists.mp (hM i) with ⟨j, hj⟩
      have hne : i ≠ j := by
        intro h
        apply M.ne_self i
        subst h
        exact hj
      rcases lt_or_gt_of_ne hne with hij | hji
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hij⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hji⟩
  have hcard : n = S.card + L.card := by
    have h1 : (S ∪ L).card = n := by
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj] at h1
    exact h1.symm
  refine ⟨S.card, ?_⟩
  calc
    n = S.card + L.card := hcard
    _ = S.card + S.card := by rw [← hS_card]

lemma not_isPerfect_of_odd {n : ℕ} (M : Matching n) (hodd : Odd n) : ¬ M.IsPerfect := by
  intro hM
  have heven : Even n := even_of_isPerfect M hM
  rcases hodd with ⟨k, hk⟩
  rcases heven with ⟨m, hm⟩
  omega

end WICK

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A] [FermionVacuum ι A]

lemma vacuum_wick_perfect_proof (w : List (Gen ι)) :
    FermionVacuum.expect ι (wordOp (A := A) w) =
      ∑ M : {M : Matching w.length // M.IsPerfect},
        (Matching.matchingSign M.1 : ℂ) * contractionProduct w M.1 := by
  rw [vacuum_wick_proof]
  exact (sum_subtype_eq_sum_ite (fun M : Matching w.length => M.IsPerfect)
    (fun M => (Matching.matchingSign M.1 : ℂ) * contractionProduct w M.1)).symm

lemma vacuum_wick_odd_proof (w : List (Gen ι)) (hodd : Odd w.length) :
    FermionVacuum.expect ι (wordOp (A := A) w) = 0 := by
  rw [vacuum_wick_proof]
  apply Finset.sum_eq_zero
  intro M _
  have hnp : ¬ M.IsPerfect := not_isPerfect_of_odd M hodd
  simp [hnp]

end WICK
