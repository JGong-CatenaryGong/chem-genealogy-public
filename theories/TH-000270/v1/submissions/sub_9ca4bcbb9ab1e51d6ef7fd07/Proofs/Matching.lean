import Definitions

namespace WICK

/-- A partial matching on `n` fermionic operator positions.  Each position is
either unpaired (`partner i = none`) or paired with one other position; the
relation is symmetric and has no fixed points. -/
structure Matching (n : ℕ) where
  partner : Fin n → Option (Fin n)
  symm : ∀ i j, partner i = some j → partner j = some i
  ne_self : ∀ i, partner i ≠ some i

namespace Matching

variable {n : ℕ}

noncomputable instance : Fintype (Matching n) := by
  classical
  refine Fintype.ofInjective (fun m : Matching n => m.partner) ?_
  intro a b h
  cases a; cases b
  simp only at h
  subst h
  rfl

noncomputable instance : DecidableEq (Matching n) := Classical.decEq _

/-- A matching is perfect if every position is paired. -/
def IsPerfect (M : Matching n) : Prop := ∀ i, (M.partner i).isSome

end Matching

noncomputable section

/-- The inverse of `Fin.succ : Fin n → Fin (n+1)` on its range. -/
noncomputable def invSucc {n : ℕ} (y : Fin (n + 1)) (h : y ≠ 0) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq (x := y) (y := (0 : Fin (n + 1))) h)

lemma succ_invSucc {n : ℕ} (y : Fin (n + 1)) (h : y ≠ 0) :
    (invSucc y h).succ = y := by
  have hspec := Classical.choose_spec
    (Fin.exists_succAbove_eq (x := y) (y := (0 : Fin (n + 1))) h)
  simpa [invSucc] using hspec

lemma invSucc_succ {n : ℕ} (y : Fin n) : invSucc (y.succ) (by simp) = y := by
  have hspec := succ_invSucc (y.succ) (by simp)
  exact (Fin.succ_inj).mp hspec

/-- The inverse of `Fin.succAbove` on its range. -/
noncomputable def invSuccAbove {n : ℕ} (j : Fin (n + 1)) (y : Fin (n + 1))
    (h : y ≠ j) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq (x := y) (y := j) h)

lemma succAbove_invSuccAbove {n : ℕ} (j : Fin (n + 1)) (y : Fin (n + 1))
    (h : y ≠ j) : j.succAbove (invSuccAbove j y h) = y := by
  exact Classical.choose_spec (Fin.exists_succAbove_eq (x := y) (y := j) h)

lemma invSuccAbove_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    invSuccAbove j (j.succAbove i) (Fin.succAbove_ne j i) = i := by
  have hspec := succAbove_invSuccAbove j (j.succAbove i) (Fin.succAbove_ne j i)
  exact (Fin.succAbove_right_injective).eq_iff.mp hspec

/-- The partner function obtained by deleting the position `r`. -/
noncomputable def eraseUnpairedPartner {n : ℕ} (m : Matching (n + 1)) (r : Fin (n + 1))
    (i : Fin n) : Option (Fin n) :=
  (m.partner (r.succAbove i)).bind fun y =>
    if hy : y = r then none else some (invSuccAbove r y hy)

lemma eraseUnpairedPartner_some {n : ℕ} (m : Matching (n + 1)) (r : Fin (n + 1))
    (i j : Fin n) (h : eraseUnpairedPartner m r i = some j) :
    m.partner (r.succAbove i) = some (r.succAbove j) := by
  unfold eraseUnpairedPartner at h
  cases hm : m.partner (r.succAbove i) with
  | none => simp [hm] at h
  | some y =>
    by_cases hy : y = r
    · simp [hm, hy] at h
    · simp only [hm, Option.bind_some, hy, ↓reduceDIte, Option.some.injEq] at h
      subst h
      rw [succAbove_invSuccAbove r y hy]

/-- Delete the position `r` from a matching. -/
noncomputable def eraseUnpaired {n : ℕ} (m : Matching (n + 1)) (r : Fin (n + 1)) :
    Matching n where
  partner := eraseUnpairedPartner m r
  symm := by
    intro i j hij
    have h1 := eraseUnpairedPartner_some m r i j hij
    have h2 : m.partner (r.succAbove j) = some (r.succAbove i) := m.symm _ _ h1
    rw [eraseUnpairedPartner]
    simp only [h2, Option.bind_some, Fin.succAbove_ne, ↓reduceDIte]
    rw [invSuccAbove_succAbove]
  ne_self := by
    intro i hi
    have h1 := eraseUnpairedPartner_some m r i i hi
    exact m.ne_self (r.succAbove i) h1

/-- The unique matching on `n` with no pairs. -/
noncomputable def emptyMatching (n : ℕ) : Matching n where
  partner := fun _ => none
  symm := by simp
  ne_self := by simp

/-- Insert an unpaired position `r` into a matching. -/
noncomputable def addUnpaired {n : ℕ} (m : Matching n) (r : Fin (n + 1)) :
    Matching (n + 1) where
  partner i :=
    if h : i = r then none
    else
      let i' : Fin n := invSuccAbove r i (by simpa using h)
      (m.partner i').map (fun j => r.succAbove j)
  symm := by
    intro i j hij
    by_cases hi : i = r
    · simp [hi] at hij
    · simp only [hi, ↓reduceDIte] at hij
      set i' : Fin n := invSuccAbove r i (by simpa using hi)
      cases hm : m.partner i' with
      | none => simp [hm] at hij
      | some j' =>
        simp only [hm, Option.map_some, Option.some.injEq] at hij
        subst hij
        have hj : r.succAbove j' ≠ r := Fin.succAbove_ne r j'
        simp only [hj, ↓reduceDIte]
        -- i = r.succAbove i'; need show invSuccAbove ... = j'
        have hi_eq : r.succAbove i' = i := succAbove_invSuccAbove r i (by simpa using hi)
        -- goal: Option.map ... (m.partner (invSuccAbove r (r.succAbove j') ...)) = some i
        have hsymm : m.partner j' = some i' := m.symm _ _ hm
        have hinv : invSuccAbove r (r.succAbove j') (Fin.succAbove_ne r j') = j' :=
          invSuccAbove_succAbove r j'
        rw [hinv]
        simpa [hsymm, hi_eq]
  ne_self := by
    intro i hi
    by_cases hir : i = r
    · simp [hir] at hi
    · simp only [hir, ↓reduceDIte] at hi
      set i' : Fin n := invSuccAbove r i (by simpa using hir)
      cases hm : m.partner i' with
      | none => simp [hm] at hi
      | some j' =>
        simp only [hm, Option.map_some, Option.some.injEq] at hi
        subst hi
        have hii : m.partner i' = some i' := by
          have hij : i' = j' := by
            simp [i', invSuccAbove_succAbove]
          rw [← hij] at hm
          exact hm
        exact m.ne_self i' hii

end

end WICK

namespace WICK

namespace Matching

variable {n : ℕ}

@[ext] lemma ext {m₁ m₂ : Matching n} (h : m₁.partner = m₂.partner) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only at h
  subst h
  rfl

end Matching

namespace Matching

variable {n : ℕ}

lemma eraseUnpaired_addUnpaired (m : Matching n) (r : Fin (n + 1)) :
    eraseUnpaired (addUnpaired m r) r = m := by
  apply Matching.ext
  funext i
  have hne : r.succAbove i ≠ r := Fin.succAbove_ne r i
  have hinv : invSuccAbove r (r.succAbove i) hne = i := invSuccAbove_succAbove r i
  unfold eraseUnpaired eraseUnpairedPartner addUnpaired
  simp only [hne, ↓reduceDIte]
  cases hm : m.partner i with
  | none => simp [hm, hinv]
  | some j => simp [hm, hinv, invSuccAbove_succAbove]

lemma addUnpaired_eraseUnpaired (m : Matching (n + 1)) (r : Fin (n + 1))
    (h : m.partner r = none) :
    addUnpaired (eraseUnpaired m r) r = m := by
  apply Matching.ext
  funext i
  by_cases hir : i = r
  · subst hir
    simp [addUnpaired, h]
  · have hne : i ≠ r := hir
    set i' : Fin n := invSuccAbove r i hne
    have hi_eq : r.succAbove i' = i := succAbove_invSuccAbove r i hne
    unfold addUnpaired eraseUnpaired eraseUnpairedPartner
    simp only [hir, ↓reduceDIte, hi_eq]
    cases hm : m.partner i with
    | none => simp [hm, succAbove_invSuccAbove]
    | some y =>
      have hy : y ≠ r := by
        intro hyr
        rw [hyr] at hm
        have hri := m.symm i r hm
        rw [h] at hri
        exact Option.some_ne_none i hri.symm
      simp [hm, hy, succAbove_invSuccAbove]

end Matching

end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

/-- Embed `Fin n` into `Fin (n+2)` leaving holes at `0` and `j.succ`. -/
noncomputable def pairEmbed (j : Fin (n + 1)) (i : Fin n) : Fin (n + 2) :=
  (j.succAbove i).succ

lemma pairEmbed_ne_zero (j : Fin (n + 1)) (i : Fin n) : pairEmbed j i ≠ 0 := by
  simp [pairEmbed]

lemma pairEmbed_ne_succ (j : Fin (n + 1)) (i : Fin n) : pairEmbed j i ≠ j.succ := by
  intro h
  have h1 : j.succAbove i = j := Fin.succ_inj.mp h
  exact Fin.succAbove_ne j i h1

lemma pred_pairEmbed (j : Fin (n + 1)) (i : Fin n) :
    (pairEmbed j i).pred (pairEmbed_ne_zero j i) = j.succAbove i := by
  simp [pairEmbed, Fin.pred_succ]

lemma succAbove_pred_pairEmbed {j : Fin (n + 1)} {y : Fin (n + 2)} (h0 : y ≠ 0)
    (hj : y.pred h0 ≠ j) :
    j.succAbove (invSuccAbove j (y.pred h0) hj) = y.pred h0 :=
  succAbove_invSuccAbove j (y.pred h0) hj

lemma pairEmbed_invSuccAbove (j : Fin (n + 1)) {y : Fin (n + 2)} (h0 : y ≠ 0)
    (hj : y.pred h0 ≠ j) :
    pairEmbed j (invSuccAbove j (y.pred h0) hj) = y := by
  unfold pairEmbed
  rw [succAbove_invSuccAbove]
  exact Fin.succ_pred y h0

/-- The partner function obtained by deleting the pair `{0, j.succ}`. -/
noncomputable def erasePairPartner (m : Matching (n + 2)) (j : Fin (n + 1))
    (i : Fin n) : Option (Fin n) :=
  (m.partner (pairEmbed j i)).bind fun y =>
    if hy0 : y = 0 then none
    else if hyj : y.pred hy0 = j then none
    else some (invSuccAbove j (y.pred hy0) hyj)

lemma erasePairPartner_some {m : Matching (n + 2)} {j : Fin (n + 1)}
    {i k : Fin n} (h : erasePairPartner m j i = some k) :
    m.partner (pairEmbed j i) = some (pairEmbed j k) := by
  unfold erasePairPartner at h
  cases hm : m.partner (pairEmbed j i) with
  | none => simp [hm] at h
  | some y =>
    by_cases hy0 : y = 0
    · simp [hm, hy0] at h
    · by_cases hyj : y.pred hy0 = j
      · simp [hm, hy0, hyj] at h
      · simp only [hm, Option.bind_some, hy0, hyj, ↓reduceDIte, Option.some.injEq] at h
        subst h
        have hy : y ≠ 0 := hy0
        have hpair := pairEmbed_invSuccAbove j hy0 hyj
        -- pairEmbed j (invSuccAbove ...) = y
        simpa [pairEmbed_invSuccAbove] using hm

/-- Delete the pair `{0, j.succ}` from a matching. -/
noncomputable def erasePair (m : Matching (n + 2)) (j : Fin (n + 1)) : Matching n where
  partner := erasePairPartner m j
  symm := by
    intro i k hik
    have h1 := erasePairPartner_some hik
    have h2 : m.partner (pairEmbed j k) = some (pairEmbed j i) := m.symm _ _ h1
    unfold erasePairPartner
    simp only [h2, Option.bind_some]
    simp [pairEmbed_ne_zero, Fin.succAbove_ne, invSuccAbove_succAbove, pred_pairEmbed]
  ne_self := by
    intro i hi
    have h1 := erasePairPartner_some (m := m) (j := j) hi
    exact m.ne_self (pairEmbed j i) h1

noncomputable def addPairPartner (m : Matching n) (j : Fin (n + 1)) (i : Fin (n + 2)) :
    Option (Fin (n + 2)) :=
  if hi0 : i = 0 then some (j.succ)
  else
    let i0 : Fin (n + 1) := i.pred hi0
    if hij : i0 = j then some 0
    else (m.partner (invSuccAbove j i0 hij)).map (fun k => pairEmbed j k)

@[simp] lemma addPairPartner_zero (m : Matching n) (j : Fin (n + 1)) :
    addPairPartner m j 0 = some (j.succ) := by
  simp [addPairPartner]

@[simp] lemma addPairPartner_succ (m : Matching n) (j : Fin (n + 1)) :
    addPairPartner m j (j.succ) = some 0 := by
  unfold addPairPartner
  simp [Fin.succ_ne_zero, Fin.pred_succ]

lemma addPairPartner_pairEmbed (m : Matching n) (j : Fin (n + 1)) (i : Fin n) :
    addPairPartner m j (pairEmbed j i) =
      (m.partner i).map (fun k => pairEmbed j k) := by
  unfold addPairPartner
  have h0 : pairEmbed j i ≠ 0 := pairEmbed_ne_zero j i
  have hpred : (pairEmbed j i).pred h0 = j.succAbove i := pred_pairEmbed j i
  simp [h0, hpred, Fin.succAbove_ne, invSuccAbove_succAbove]
/-- Insert a pair `{0, j.succ}` into a matching. -/
noncomputable def addPair (m : Matching n) (j : Fin (n + 1)) : Matching (n + 2) where
  partner := addPairPartner m j
  symm := by
    intro i k hik
    by_cases hi0 : i = 0
    · subst hi0
      rw [addPairPartner_zero] at hik
      simp only [Option.some.injEq] at hik
      subst hik
      simp [addPairPartner_succ]
    · set i0 : Fin (n + 1) := i.pred hi0 with hi0def
      have hi_succ : i0.succ = i := by rw [hi0def]; exact Fin.succ_pred i hi0
      by_cases hij : i0 = j
      · have hi : i = j.succ := by rw [← hi_succ, hij]
        subst hi
        rw [addPairPartner_succ] at hik
        simp only [Option.some.injEq] at hik
        subst hik
        simp [addPairPartner_zero]
      · have hi' : pairEmbed j (invSuccAbove j i0 hij) = i := by
          unfold pairEmbed
          rw [succAbove_invSuccAbove]
          exact hi_succ
        rw [← hi'] at hik
        rw [addPairPartner_pairEmbed] at hik
        cases hm : m.partner (invSuccAbove j i0 hij) with
        | none => simp [hm] at hik
        | some k' =>
          simp only [hm, Option.map_some, Option.some.injEq] at hik
          subst hik
          rw [addPairPartner_pairEmbed]
          rw [m.symm _ _ hm]
          simp only [Option.map_some, Option.some.injEq]
          exact hi' 
  ne_self := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [addPairPartner_zero] at hi
      simp only [Option.some.injEq] at hi
      exact Fin.succ_ne_zero j hi
    · set i0 : Fin (n + 1) := i.pred hi0 with hi0def
      have hi_succ : i0.succ = i := by rw [hi0def]; exact Fin.succ_pred i hi0
      by_cases hij : i0 = j
      · have hi' : i = j.succ := by rw [← hi_succ, hij]
        subst hi'
        rw [addPairPartner_succ] at hi
        simp only [Option.some.injEq] at hi
        exact Fin.succ_ne_zero j hi.symm
      · have hi' : pairEmbed j (invSuccAbove j i0 hij) = i := by
          unfold pairEmbed
          rw [succAbove_invSuccAbove]
          exact hi_succ
        rw [← hi'] at hi
        rw [addPairPartner_pairEmbed] at hi
        cases hm : m.partner (invSuccAbove j i0 hij) with
        | none => simp [hm] at hi
        | some k' =>
          simp only [hm, Option.map_some, Option.some.injEq] at hi
          have hk : k' = invSuccAbove j i0 hij := by
            have h' : j.succAbove k' = j.succAbove (invSuccAbove j i0 hij) := by
              simpa [pairEmbed] using hi
            exact (Fin.succAbove_right_inj (p := j)).mp h'
          have hbad : m.partner (invSuccAbove j i0 hij) = some (invSuccAbove j i0 hij) := by
            rw [hk] at hm
            exact hm
          exact m.ne_self _ hbad

@[simp] lemma addPair_proj_zero (m : Matching n) (j : Fin (n + 1)) :
    (addPair m j).partner 0 = some (j.succ) := addPairPartner_zero m j

@[simp] lemma addPair_proj_succ (m : Matching n) (j : Fin (n + 1)) :
    (addPair m j).partner (j.succ) = some 0 := addPairPartner_succ m j

lemma addPair_proj_pairEmbed (m : Matching n) (j : Fin (n + 1)) (i : Fin n) :
    (addPair m j).partner (pairEmbed j i) =
      (m.partner i).map (fun k => pairEmbed j k) := addPairPartner_pairEmbed m j i


lemma erasePair_addPair (m : Matching n) (j : Fin (n + 1)) :
    erasePair (addPair m j) j = m := by
  apply Matching.ext
  funext i
  change erasePairPartner (addPair m j) j i = m.partner i
  unfold erasePairPartner
  rw [addPair_proj_pairEmbed]
  cases hm : m.partner i with
  | none => simp [hm]
  | some y =>
    simp [hm, pairEmbed_ne_zero, Fin.succAbove_ne, invSuccAbove_succAbove, pred_pairEmbed]

lemma addPair_erasePair (m : Matching (n + 2)) (j : Fin (n + 1))
    (h0 : m.partner 0 = some (j.succ)) :
    addPair (erasePair m j) j = m := by
  apply Matching.ext
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    rw [addPair_proj_zero, h0]
  · set i0 : Fin (n + 1) := i.pred hi0 with hi0def
    have hi_succ : i0.succ = i := by rw [hi0def]; exact Fin.succ_pred i hi0
    by_cases hij : i0 = j
    · have hi : i = j.succ := by rw [← hi_succ, hij]
      subst hi
      rw [addPair_proj_succ]
      exact (m.symm 0 (j.succ) h0).symm
    · have hi' : pairEmbed j (invSuccAbove j i0 hij) = i := by
        unfold pairEmbed
        rw [succAbove_invSuccAbove]
        exact hi_succ
      rw [← hi']
      set k : Fin n := invSuccAbove j i0 hij
      rw [addPair_proj_pairEmbed]
      change ((erasePair m j).partner k).map (fun k => pairEmbed j k) =
        m.partner (pairEmbed j k)
      change (erasePairPartner m j k).map (fun k => pairEmbed j k) =
        m.partner (pairEmbed j k)
      unfold erasePairPartner
      cases hm : m.partner (pairEmbed j k) with
      | none => simp [hm]
      | some y =>
        have hy0 : y ≠ 0 := by
          intro hy
          subst y
          have hsym := m.symm (pairEmbed j k) 0 hm
          rw [h0] at hsym
          exact pairEmbed_ne_succ j k (Option.some.inj hsym.symm)
        have hyj : y.pred hy0 ≠ j := by
          intro hpredj
          have hy : y = j.succ := by
            rw [← Fin.succ_pred y hy0, hpredj]
          have hm' : m.partner (pairEmbed j k) = some (j.succ) := by rw [hy] at hm; exact hm
          have hsym := m.symm (pairEmbed j k) (j.succ) hm'
          have hjs : m.partner (j.succ) = some 0 := m.symm 0 (j.succ) h0
          rw [hjs] at hsym
          exact pairEmbed_ne_zero j k (Option.some.inj hsym).symm
        simp [hm, hy0, hyj, pairEmbed_invSuccAbove]

end Matching
end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

/-- Contract the (unpaired) position `j` with a new operator inserted at position 0.
The new matching lives on `Fin (n+1)` and pairs `0` with `j.succ`. -/
noncomputable def insertPairAtZeroPartner (m : Matching n) (j : Fin n) :
    Fin (n + 1) → Option (Fin (n + 1)) :=
  fun i =>
    if hi0 : i = 0 then some (j.succ)
    else
      let i' : Fin n := i.pred hi0
      if hi' : i' = j then some 0
      else (m.partner i').map Fin.succ

@[simp] lemma insertPairAtZeroPartner_zero (m : Matching n) (j : Fin n) :
    insertPairAtZeroPartner m j 0 = some (j.succ) := by
  simp [insertPairAtZeroPartner]

lemma insertPairAtZeroPartner_succ (m : Matching n) (j : Fin n) :
    insertPairAtZeroPartner m j (j.succ) = some 0 := by
  unfold insertPairAtZeroPartner
  simp [Fin.succ_ne_zero, Fin.pred_succ]

lemma insertPairAtZeroPartner_succ_of_ne (m : Matching n) (j k : Fin n) (hk : k ≠ j) :
    insertPairAtZeroPartner m j k.succ = (m.partner k).map Fin.succ := by
  unfold insertPairAtZeroPartner
  simp [Fin.succ_ne_zero, Fin.pred_succ, hk]

noncomputable def insertPairAtZero (m : Matching n) (j : Fin n)
    (hj : m.partner j = none) : Matching (n + 1) where
  partner := insertPairAtZeroPartner m j
  symm := by
    intro i k hik
    by_cases hi0 : i = 0
    · subst hi0
      rw [insertPairAtZeroPartner_zero] at hik
      simp only [Option.some.injEq] at hik
      subst hik
      exact insertPairAtZeroPartner_succ m j
    · have hi_eq : (i.pred hi0).succ = i := Fin.succ_pred i hi0
      by_cases hij : i.pred hi0 = j
      · have hi : i = j.succ := by rw [← hi_eq, hij]
        subst hi
        rw [insertPairAtZeroPartner_succ] at hik
        simp only [Option.some.injEq] at hik
        subst hik
        exact insertPairAtZeroPartner_zero m j
      · have hik' : insertPairAtZeroPartner m j (i.pred hi0).succ =
            (m.partner (i.pred hi0)).map Fin.succ :=
          insertPairAtZeroPartner_succ_of_ne m j (i.pred hi0) hij
        rw [← hi_eq, hik'] at hik
        cases hm : m.partner (i.pred hi0) with
        | none => simp [hm] at hik
        | some k' =>
          simp only [hm, Option.map_some, Option.some.injEq] at hik
          subst hik
          have hk'j : k' ≠ j := by
            intro hk'j
            rw [hk'j] at hm
            have hsym := m.symm _ _ hm
            rw [hj] at hsym
            exact Option.some_ne_none (i.pred hi0) hsym.symm
          rw [insertPairAtZeroPartner_succ_of_ne m j k' hk'j]
          rw [m.symm _ _ hm]
          simp [hi_eq]
  ne_self := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [insertPairAtZeroPartner_zero] at hi
      simp only [Option.some.injEq] at hi
      exact Fin.succ_ne_zero j hi
    · have hi_eq : (i.pred hi0).succ = i := Fin.succ_pred i hi0
      by_cases hij : i.pred hi0 = j
      · have hi' : i = j.succ := by rw [← hi_eq, hij]
        subst hi'
        rw [insertPairAtZeroPartner_succ] at hi
        simp only [Option.some.injEq] at hi
        exact Fin.succ_ne_zero j hi.symm
      · have hik' : insertPairAtZeroPartner m j (i.pred hi0).succ =
            (m.partner (i.pred hi0)).map Fin.succ :=
          insertPairAtZeroPartner_succ_of_ne m j (i.pred hi0) hij
        rw [← hi_eq, hik'] at hi
        cases hm : m.partner (i.pred hi0) with
        | none => simp [hm] at hi
        | some k' =>
          simp only [hm, Option.map_some, Option.some.injEq] at hi
          have hki : k' = i.pred hi0 := Fin.succ_injective _ hi
          rw [hki] at hm
          exact m.ne_self (i.pred hi0) hm

end Matching
end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

@[simp] lemma insertPairAtZero_partner_zero (m : Matching n) (j : Fin n)
    (hj : m.partner j = none) :
    (insertPairAtZero m j hj).partner 0 = some (j.succ) :=
  insertPairAtZeroPartner_zero m j

@[simp] lemma insertPairAtZero_partner_succ (m : Matching n) (j : Fin n)
    (hj : m.partner j = none) :
    (insertPairAtZero m j hj).partner (j.succ) = some 0 :=
  insertPairAtZeroPartner_succ m j

lemma insertPairAtZero_partner_succ_of_ne (m : Matching n) (j k : Fin n)
    (hj : m.partner j = none) (hk : k ≠ j) :
    (insertPairAtZero m j hj).partner k.succ = (m.partner k).map Fin.succ :=
  insertPairAtZeroPartner_succ_of_ne m j k hk

@[simp] lemma addUnpaired_partner_self (m : Matching n) (r : Fin (n + 1)) :
    (addUnpaired m r).partner r = none := by
  simp [addUnpaired]

lemma addUnpaired_partner_succAbove (m : Matching n) (r : Fin (n + 1)) (i : Fin n) :
    (addUnpaired m r).partner (r.succAbove i) =
      (m.partner i).map (fun j => r.succAbove j) := by
  unfold addUnpaired
  simp [Fin.succAbove_ne, invSuccAbove_succAbove]

lemma insertPairAtZero_addUnpaired (m : Matching n) (r : Fin (n + 1)) :
    insertPairAtZero (addUnpaired m r) r (by simp [addUnpaired]) = addPair m r := by
  apply Matching.ext
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · set i0 : Fin (n + 1) := i.pred hi0 with hi0def
    have hi_succ : i0.succ = i := by rw [hi0def]; exact Fin.succ_pred i hi0
    by_cases hij : i0 = r
    · have hi : i = r.succ := by rw [← hi_succ, hij]
      subst hi
      simp [addPair]
    · have hi' : pairEmbed r (invSuccAbove r i0 hij) = i := by
        unfold pairEmbed
        rw [succAbove_invSuccAbove]
        exact hi_succ
      rw [← hi']
      unfold pairEmbed
      rw [insertPairAtZero_partner_succ_of_ne]
      · rw [addUnpaired_partner_succAbove]
        change Option.map Fin.succ
            (Option.map (fun j => r.succAbove j) (m.partner (invSuccAbove r i0 hij))) =
          (addPair m r).partner (pairEmbed r (invSuccAbove r i0 hij))
        rw [addPair_proj_pairEmbed]
        rw [Option.map_map]
        rfl
      · exact Fin.succAbove_ne r (invSuccAbove r i0 hij)

@[simp] lemma erasePair_insertPairAtZero (m : Matching (n + 1)) (j : Fin (n + 1))
    (hj : m.partner j = none) :
    erasePair (insertPairAtZero m j hj) j = eraseUnpaired m j := by
  apply Matching.ext
  funext k
  change erasePairPartner (insertPairAtZero m j hj) j k = eraseUnpairedPartner m j k
  unfold erasePairPartner eraseUnpairedPartner
  have hN : (insertPairAtZero m j hj).partner (pairEmbed j k) =
      (m.partner (j.succAbove k)).map Fin.succ := by
    unfold pairEmbed
    rw [insertPairAtZero_partner_succ_of_ne m j (j.succAbove k) hj (Fin.succAbove_ne j k)]
  rw [hN]
  cases hm : m.partner (j.succAbove k) with
  | none => simp [hm]
  | some y =>
    have hyj : y ≠ j := by
      intro hyj
      rw [hyj] at hm
      have hsym := m.symm _ _ hm
      rw [hj] at hsym
      exact Option.some_ne_none (j.succAbove k) hsym.symm
    simp [hm, hyj, invSuccAbove_succAbove]

end Matching
end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

/-- The disjoint union of a matching on `n` positions (new operator unpaired)
and a matching on `n` positions together with one of its unpaired positions
(new operator contracted with that position). -/
abbrev SplitMatching (n : ℕ) : Type :=
  (Matching n) ⊕ {x : Matching n × Fin n // x.1.partner x.2 = none}

noncomputable def splitToMatching : SplitMatching n → Matching (n + 1)
  | Sum.inl m => addUnpaired m 0
  | Sum.inr x => insertPairAtZero x.1.1 x.1.2 x.2

noncomputable def matchingToSplit : (n : ℕ) → Matching (n + 1) → SplitMatching n
  | 0, m => Sum.inl (eraseUnpaired m 0)
  | n + 1, m =>
      if h : (m.partner 0).isSome = true then
        let k : Fin (n + 2) := (m.partner 0).get h
        have hk : k ≠ 0 := by
          intro hk0
          apply m.ne_self 0
          rw [← Option.some_get h]
          change some k = some 0
          rw [hk0]
        let j : Fin (n + 1) := invSucc k hk
        Sum.inr ⟨(addUnpaired (erasePair m j) j, j), by simp [addUnpaired]⟩
      else
        Sum.inl (eraseUnpaired m 0)

lemma matchingToSplit_zero (m : Matching 1) :
    matchingToSplit 0 m = Sum.inl (eraseUnpaired m 0) := rfl

lemma matchingToSplit_succ_none (m : Matching (n + 2)) (h : m.partner 0 = none) :
    matchingToSplit (n + 1) m = Sum.inl (eraseUnpaired m 0) := by
  have hs : ¬ ((m.partner 0).isSome = true) := by simp [h]
  simp [matchingToSplit, hs]

lemma matchingToSplit_succ_some (m : Matching (n + 2)) {k : Fin (n + 2)}
    (h : m.partner 0 = some k) :
    matchingToSplit (n + 1) m =
      Sum.inr (⟨(addUnpaired (erasePair m (invSucc k (by
        intro hk0; exact m.ne_self 0 (by simpa [hk0] using h)))) (invSucc k (by
        intro hk0; exact m.ne_self 0 (by simpa [hk0] using h))),
        invSucc k (by intro hk0; exact m.ne_self 0 (by simpa [hk0] using h))),
          by simp [addUnpaired]⟩ : {x : Matching (n + 1) × Fin (n + 1) // x.1.partner x.2 = none}) := by
  have hs : (m.partner 0).isSome = true := by simp [h]
  simp [matchingToSplit, hs, h]

lemma partner_zero_none_of_matching_one (m : Matching 1) : m.partner 0 = none := by
  cases h : m.partner 0 with
  | none => rfl
  | some k =>
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    exact absurd h (m.ne_self 0)

lemma splitToMatching_matchingToSplit (m : Matching (n + 1)) :
    splitToMatching (matchingToSplit n m) = m := by
  cases n with
  | zero =>
    rw [matchingToSplit_zero]
    simp only [splitToMatching]
    rw [addUnpaired_eraseUnpaired m 0 (partner_zero_none_of_matching_one m)]
  | succ n =>
    by_cases h0 : m.partner 0 = none
    · rw [matchingToSplit_succ_none m h0]
      simp only [splitToMatching]
      rw [addUnpaired_eraseUnpaired m 0 h0]
    · cases h : m.partner 0 with
      | none => exact absurd h h0
      | some k =>
        have hk : k ≠ 0 := by
          intro hk0
          exact m.ne_self 0 (by simpa [hk0] using h)
        set j : Fin (n + 1) := invSucc k hk
        have hjs : j.succ = k := succ_invSucc k hk
        rw [matchingToSplit_succ_some m h]
        simp only [splitToMatching]
        have hjsucc : m.partner 0 = some (j.succ) := by
          rw [← hjs] at h
          exact h
        rw [insertPairAtZero_addUnpaired]
        exact addPair_erasePair m j hjsucc

end Matching
end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

lemma matchingToSplit_splitToMatching (x : SplitMatching n) :
    matchingToSplit n (splitToMatching x) = x := by
  rcases x with M | hx
  · cases n with
    | zero =>
      change matchingToSplit 0 (addUnpaired M 0) = Sum.inl M
      rw [matchingToSplit_zero, eraseUnpaired_addUnpaired]
    | succ n =>
      change matchingToSplit (n + 1) (addUnpaired M 0) = Sum.inl M
      rw [matchingToSplit_succ_none _ (by simp), eraseUnpaired_addUnpaired]
  · rcases hx with ⟨⟨M, j⟩, hj⟩
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      set k : Fin (n + 2) := j.succ
      have hN : (insertPairAtZero M j hj).partner 0 = some k := by
        simp [k, insertPairAtZero]
      change matchingToSplit (n + 1) (insertPairAtZero M j hj) =
        Sum.inr (⟨(M, j), hj⟩ : {x : Matching (n + 1) × Fin (n + 1) // x.1.partner x.2 = none})
      rw [matchingToSplit_succ_some _ hN]
      congr 1
      apply Subtype.ext
      simp only [Prod.mk.injEq]
      constructor
      · simp only [k, invSucc_succ, erasePair_insertPairAtZero]
        exact addUnpaired_eraseUnpaired M j hj
      · simp only [k, invSucc_succ]

noncomputable def splitEquiv (n : ℕ) : SplitMatching n ≃ Matching (n + 1) where
  toFun := splitToMatching
  invFun := matchingToSplit n
  left_inv := matchingToSplit_splitToMatching
  right_inv := splitToMatching_matchingToSplit

end Matching
end WICK

namespace WICK
namespace Matching
variable {n : ℕ}

/-- The list of unpaired positions of a matching, in increasing order. -/
noncomputable def unpairedPositions (m : Matching n) : List (Fin n) :=
  (List.finRange n).filter (fun i => (m.partner i).isNone)

lemma mem_unpairedPositions (m : Matching n) (i : Fin n) :
    i ∈ unpairedPositions m ↔ m.partner i = none := by
  simp [unpairedPositions, List.mem_filter, List.mem_finRange]

lemma nodup_unpairedPositions (m : Matching n) : (unpairedPositions m).Nodup := by
  unfold unpairedPositions
  exact (List.nodup_finRange n).filter _

end Matching
end WICK
