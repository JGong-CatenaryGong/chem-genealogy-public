/-
Copyright: ChemLean formalization of TH-000150 (HOSOYA).
-/
import Statements

/-!
# Proofs for the Hosoya index recurrences

The counting is organised in two layers.

* `Hosoya.hosoyaIndex G` counts the matchings of an arbitrary finite simple graph `G`
  (the empty matching included).
* `Hosoya.chainMatchFrom a k` counts the matchings inside `k` consecutive edge slots of the
  infinite path on `ℕ`.  All combinatorial work happens on this second, index-based layer,
  where inserting and erasing the top edge is a genuine `Finset` operation on a single
  ambient type.  A transport lemma along `Sym2.map (Fin.val)` carries the count back to the
  graph `P_n` and `C_n`.
-/

namespace Hosoya

open Finset

variable {V : Type*}

/-! ### Elementary facts about edge-disjoint families -/

section Basic

variable [DecidableEq V]

theorem edgeDisjoint_empty : EdgeDisjoint (∅ : Finset (Sym2 V)) := by
  rw [edgeDisjoint_iff]
  simp

theorem edgeDisjoint_subset {M N : Finset (Sym2 V)} (h : N ⊆ M) (hM : EdgeDisjoint M) :
    EdgeDisjoint N := by
  rw [edgeDisjoint_iff] at hM ⊢
  exact fun e he f hf hne => hM e (h he) f (h hf) hne

theorem edgeDisjoint_singleton (e : Sym2 V) : EdgeDisjoint ({e} : Finset (Sym2 V)) := by
  rw [edgeDisjoint_iff]
  intro a ha b hb hab
  rw [mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem edgeDisjoint_insert {e : Sym2 V} {M : Finset (Sym2 V)} (he : e ∉ M) :
    EdgeDisjoint (insert e M) ↔ EdgeDisjoint M ∧ ∀ f ∈ M, Disjoint e.toFinset f.toFinset := by
  rw [edgeDisjoint_iff]
  constructor
  · intro h
    refine ⟨fun a ha b hb hne => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hne,
      fun f hf => ?_⟩
    exact h e (mem_insert_self e M) f (mem_insert_of_mem hf) (fun hc => he (hc ▸ hf))
  · rintro ⟨hM, htop⟩ a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact htop b hb
    · rcases hb with rfl | hb
      · exact (htop a ha).symm
      · exact hM a ha b hb hab

theorem toFinset_unitEdge (t : ℕ) : (unitEdge t).toFinset = {t, t + 1} :=
  Sym2.toFinset_mk_eq

theorem disjoint_unitEdge_iff {t u : ℕ} :
    Disjoint (unitEdge t).toFinset (unitEdge u).toFinset ↔ u + 1 < t ∨ t + 1 < u := by
  rw [toFinset_unitEdge, toFinset_unitEdge, Finset.disjoint_left]
  constructor
  · intro h
    by_cases h1 : u + 1 < t
    · exact Or.inl h1
    · by_cases h2 : t + 1 < u
      · exact Or.inr h2
      · exfalso
        have hx1 : max t u ∈ ({t, t + 1} : Finset ℕ) := by
          rw [Finset.mem_insert, Finset.mem_singleton]; omega
        have hx2 : max t u ∈ ({u, u + 1} : Finset ℕ) := by
          rw [Finset.mem_insert, Finset.mem_singleton]; omega
        exact h hx1 hx2
  · rintro (h | h) x hx hx'
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega

end Basic

/-! ### The edge set of a graph -/

section EdgePairs

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_edgePairs {e : Sym2 V} :
    e ∈ edgePairs G ↔ ∃ a b : V, G.Adj a b ∧ e = Sym2.mk a b := by
  rw [edgePairs, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_filter] at hp
    exact ⟨p.1, p.2, hp.2, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨(a, b), by simp [hab], rfl⟩

theorem mem_edgeSet_iff {e : Sym2 V} : e ∈ G.edgeSet ↔ ∃ a b : V, G.Adj a b ∧ e = Sym2.mk a b := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      exact ⟨a, b, h, rfl⟩
    · rintro ⟨a', b', h', he⟩
      rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'
      · exact h'.symm

/-- `edgePairs G` really is the edge set of `G`, in the form Mathlib records it. -/
theorem edgePairs_eq_edgeFinset : edgePairs G = G.edgeFinset := by
  ext e
  rw [mem_edgePairs, SimpleGraph.mem_edgeFinset, mem_edgeSet_iff]

/-- `Z(G)` as a count over all `Finset`s of unordered pairs, restricted to subfamilies of the
edge set.  This is the form used in the transport lemmas. -/
theorem hosoyaIndex_eq_filter :
    hosoyaIndex G =
      ((univ : Finset (Finset (Sym2 V))).filter
        (fun M => M ⊆ edgePairs G ∧ EdgeDisjoint M)).card := by
  unfold hosoyaIndex
  congr 1
  ext M
  simp [and_comm]

end EdgePairs

/-! ### Chains of consecutive edge slots -/

theorem unitEdge_injective : Function.Injective unitEdge := by
  intro i j h
  have h' : Sym2.mk i (i + 1) = Sym2.mk j (j + 1) := h
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1
  · omega

theorem unitEdge_mem_self (t : ℕ) : t ∈ unitEdge t := by
  rw [unitEdge]
  exact Sym2.mem_mk_left t (t + 1)

theorem succ_mem_unitEdge (t : ℕ) : t + 1 ∈ unitEdge t := by
  rw [unitEdge]
  exact Sym2.mem_mk_right t (t + 1)

theorem unitEdge_eq_iff {t u : ℕ} : unitEdge t = unitEdge u ↔ t = u :=
  ⟨fun h => unitEdge_injective h, fun h => by rw [h]⟩

theorem mem_chainEdgesFrom {a k : ℕ} {x : Sym2 ℕ} :
    x ∈ chainEdgesFrom a k ↔ ∃ i, i < k ∧ x = unitEdge (a + i) := by
  rw [chainEdgesFrom, mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, mem_range.mp hi, h.symm⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, mem_range.mpr hi, h.symm⟩

theorem unitEdge_mem_chainEdgesFrom {a k t : ℕ} :
    unitEdge t ∈ chainEdgesFrom a k ↔ a ≤ t ∧ t < a + k := by
  rw [mem_chainEdgesFrom]
  constructor
  · rintro ⟨i, hi, h⟩
    have h' : a + i = t := unitEdge_eq_iff.mp h.symm
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨t - a, by omega, ?_⟩
    have h' : a + (t - a) = t := by omega
    rw [h']

theorem chainEdgesFrom_succ (a k : ℕ) :
    chainEdgesFrom a (k + 1) = insert (unitEdge (a + k)) (chainEdgesFrom a k) := by
  ext x
  rw [mem_chainEdgesFrom, mem_insert, mem_chainEdgesFrom]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inr ⟨i, hi, h⟩
    · exact Or.inl h
  · rintro (rfl | ⟨i, hi, h⟩)
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩

theorem chainEdgesFrom_zero (a : ℕ) : chainEdgesFrom a 0 = ∅ := by
  rw [chainEdgesFrom, range_zero, image_empty]

theorem unitEdge_notMem_chainEdgesFrom (a k : ℕ) : unitEdge (a + k) ∉ chainEdgesFrom a k := by
  rw [unitEdge_mem_chainEdgesFrom]
  omega

theorem chainMatchFrom_zero (a : ℕ) : chainMatchFrom a 0 = 1 := by
  unfold chainMatchFrom
  rw [chainEdgesFrom_zero, powerset_empty, filter_singleton, if_pos edgeDisjoint_empty]
  rfl

theorem chainMatchFrom_one (a : ℕ) : chainMatchFrom a 1 = 2 := by
  unfold chainMatchFrom
  rw [show (1 : ℕ) = 0 + 1 from rfl, chainEdgesFrom_succ a 0, chainEdgesFrom_zero,
    powerset_insert, powerset_empty, image_singleton]
  have hne : unitEdge (a + 0) ∉ (∅ : Finset (Sym2 ℕ)) := by simp
  rw [show ((insert (unitEdge (a + 0)) (∅ : Finset (Sym2 ℕ))) :
      Finset (Sym2 ℕ)) = {unitEdge (a + 0)} from rfl]
  rw [filter_union, filter_singleton, if_pos edgeDisjoint_empty, filter_singleton,
    if_pos (edgeDisjoint_singleton _)]
  rw [singleton_union]
  have hne' : (∅ : Finset (Sym2 ℕ)) ≠ {unitEdge (a + 0)} := by
    intro h
    have : unitEdge (a + 0) ∈ (∅ : Finset (Sym2 ℕ)) := by
      rw [h]; simp
    exact absurd this (by simp)
  rw [card_insert_of_notMem (by simpa using hne')]
  rfl

/-! ### The chain recurrence -/

/-- Monotonicity of the chain of edge slots. -/
theorem chainEdgesFrom_mono {a : ℕ} {k l : ℕ} (h : k ≤ l) :
    chainEdgesFrom a k ⊆ chainEdgesFrom a l := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_chainEdgesFrom.mp hx
  exact mem_chainEdgesFrom.mpr ⟨i, lt_of_lt_of_le hi h, rfl⟩
/-- Conditioning on whether the topmost edge slot is used: the two cases assemble into the
path recurrence for the matching count. -/
theorem chainMatchFrom_succ_succ (a k : ℕ) :
    chainMatchFrom a (k + 2) = chainMatchFrom a (k + 1) + chainMatchFrom a k := by
  have hstep : chainEdgesFrom a (k + 2) =
      insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1)) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, chainEdgesFrom_succ]
  have hnot : unitEdge (a + (k + 1)) ∉ chainEdgesFrom a (k + 1) :=
    unitEdge_notMem_chainEdgesFrom a (k + 1)
  have hsplit : (insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
        EdgeDisjoint
      = ((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
            (fun M => unitEdge (a + (k + 1)) ∈ M ∧ EdgeDisjoint M))
        ∪ ((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
            (fun M => unitEdge (a + (k + 1)) ∉ M ∧ EdgeDisjoint M)) := by
    ext M
    simp only [mem_filter, mem_union, mem_powerset]
    tauto
  have hdisj : Disjoint
      ((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
        (fun M => unitEdge (a + (k + 1)) ∈ M ∧ EdgeDisjoint M))
      ((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
        (fun M => unitEdge (a + (k + 1)) ∉ M ∧ EdgeDisjoint M)) := by
    rw [Finset.disjoint_left]
    intro M hM hM'
    simp only [mem_filter] at hM hM'
    exact hM'.2.1 hM.2.1
  have hAbsent :
      ((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
          (fun M => unitEdge (a + (k + 1)) ∉ M ∧ EdgeDisjoint M))
        = (chainEdgesFrom a (k + 1)).powerset.filter EdgeDisjoint := by
    ext M
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hsub, hT, hD⟩
      refine ⟨fun f hf => ?_, hD⟩
      have h' := hsub hf
      rw [mem_insert] at h'
      rcases h' with h' | h'
      · exact absurd (h' ▸ hf) hT
      · exact h'
    · rintro ⟨hsub, hD⟩
      refine ⟨fun f hf => mem_insert_of_mem (hsub hf), fun h => ?_, hD⟩
      exact hnot (hsub h)
  have hPresent :
      (((insert (unitEdge (a + (k + 1))) (chainEdgesFrom a (k + 1))).powerset.filter
          (fun M => unitEdge (a + (k + 1)) ∈ M ∧ EdgeDisjoint M)).card)
        = ((chainEdgesFrom a k).powerset.filter EdgeDisjoint).card := by
    refine Finset.card_nbij' (fun M => M.erase (unitEdge (a + (k + 1))))
      (fun M => insert (unitEdge (a + (k + 1))) M) ?_ ?_ ?_ ?_
    · -- erasing the top edge lands in the shorter chain
      intro M hM
      simp only [mem_filter, mem_powerset, Finset.mem_coe] at hM ⊢
      obtain ⟨hsub, hT, hD⟩ := hM
      refine ⟨fun f hf => ?_, edgeDisjoint_subset (Finset.erase_subset _ _) hD⟩
      have hf' : f ∈ M := Finset.mem_of_mem_erase hf
      have hfne : f ≠ unitEdge (a + (k + 1)) := Finset.ne_of_mem_erase hf
      have hmem : f ∈ chainEdgesFrom a (k + 1) := by
        have h' := hsub hf'
        rw [mem_insert] at h'
        rcases h' with h' | h'
        · exact absurd h' hfne
        · exact h'
      obtain ⟨i, hi, hfi⟩ := mem_chainEdgesFrom.mp hmem
      have hdisjE : Disjoint (unitEdge (a + (k + 1))).toFinset f.toFinset :=
        (edgeDisjoint_iff.mp hD) (unitEdge (a + (k + 1))) hT f hf' (Ne.symm hfne)
      rw [hfi] at hdisjE
      rw [disjoint_unitEdge_iff] at hdisjE
      rw [hfi]
      rw [unitEdge_mem_chainEdgesFrom]
      rcases hdisjE with hd | hd
      · omega
      · omega
    · -- inserting the top edge lands in the longer chain
      intro M hM
      simp only [mem_filter, mem_powerset, Finset.mem_coe] at hM ⊢
      obtain ⟨hsub, hD⟩ := hM
      have hnot' : unitEdge (a + (k + 1)) ∉ M :=
        fun h => hnot (chainEdgesFrom_mono (Nat.le_succ k) (hsub h))
      refine ⟨fun f hf => ?_, Finset.mem_insert_self _ _, ?_⟩
      · rw [mem_insert] at hf ⊢
        rcases hf with hf | hf
        · exact Or.inl hf
        · exact Or.inr (chainEdgesFrom_mono (Nat.le_succ k) (hsub hf))
      · rw [edgeDisjoint_insert hnot']
        refine ⟨hD, fun f hf => ?_⟩
        obtain ⟨i, hi, hfi⟩ := mem_chainEdgesFrom.mp (hsub hf)
        rw [hfi, disjoint_unitEdge_iff]
        left
        omega
    · -- erase after insert
      intro M hM
      simp only [mem_filter, mem_powerset, Finset.mem_coe] at hM
      exact Finset.insert_erase hM.2.1
    · -- insert after erase
      intro M hM
      simp only [mem_filter, mem_powerset, Finset.mem_coe] at hM
      exact Finset.erase_insert (fun h => hnot (chainEdgesFrom_mono (Nat.le_succ k) (hM.1 h)))
  unfold chainMatchFrom
  rw [hstep, hsplit, Finset.card_union_of_disjoint hdisj, hAbsent, hPresent, add_comm]

/-- Closed form: `k` consecutive edge slots carry `F_{k+2}` matchings. -/
theorem chainMatchFrom_eq_fib (a k : ℕ) : chainMatchFrom a k = Nat.fib (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [chainMatchFrom_zero]; decide
  | one => rw [chainMatchFrom_one]; decide
  | more k ih1 ih2 =>
    have h0 : chainMatchFrom a k = Nat.fib (k + 2) := ih1
    have h1 : chainMatchFrom a (k + 1) = Nat.fib (k + 2 + 1) := ih2
    rw [chainMatchFrom_succ_succ, h0, h1, Nat.fib_add_two (n := k + 2)]
    omega

end Hosoya
