import Proofs.Bridge

namespace Hosoya

open Finset

/-! ### Elementary arithmetic helpers (kept separate to keep contexts simple) -/

theorem aux_lt_succ_lt {t n : ℕ} (ht : t < n - 1) : t + 1 < n := by omega

theorem aux_one_le {t : ℕ} (h : t ≠ 0) : 1 ≤ t := by omega

theorem aux_lt_pred {t n : ℕ} (ht : t < n - 1) (h : t + 1 ≠ n - 1) : t < n - 2 := by omega

theorem aux_eq_pred {a n : ℕ} (h : a + 1 = n) : a = n - 1 := by omega

theorem aux_succ_le {t n : ℕ} (h : t < n - 1) : t + 2 ≤ n := by omega

theorem aux_lt_pred_of_succ_lt {t n : ℕ} (h : t + 1 < n) : t < n - 1 := by omega

theorem aux_lt_pred_zero {t n : ℕ} (h : t + 1 < n) : t < 0 + (n - 1) := by omega

theorem aux_succ_pred {b n : ℕ} (h : b = n - 1) (hn : 1 ≤ n) : b + 1 = n := by omega

/-! ### Slot bookkeeping for the chain -/

theorem mem_chainEdgesFrom_zero {n : ℕ} {e : Sym2 ℕ} :
    e ∈ chainEdgesFrom 0 (n - 1) ↔ ∃ t, t < n - 1 ∧ e = unitEdge t := by
  rw [mem_chainEdgesFrom]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by omega, by simpa using h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, by omega, by simpa using h⟩

theorem mem_chainEdgesFrom_one {n : ℕ} (hn : 3 ≤ n) {e : Sym2 ℕ} :
    e ∈ chainEdgesFrom 1 (n - 3) ↔ ∃ t, 1 ≤ t ∧ t < n - 2 ∧ e = unitEdge t := by
  rw [mem_chainEdgesFrom]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨1 + i, by omega, by omega, h⟩
  · rintro ⟨t, h1, h2, h⟩
    refine ⟨t - 1, by omega, ?_⟩
    rw [show 1 + (t - 1) = t from by omega]
    exact h

/-- The closing edge is not one of the chain slots. -/
theorem closingEdge_notMem_chain (n : ℕ) (hn : 3 ≤ n) :
    Sym2.mk 0 (n - 1) ∉ chainEdgesFrom 0 (n - 1) := by
  intro h
  obtain ⟨t, ht, hte⟩ := mem_chainEdgesFrom_zero.mp h
  have hte' : Sym2.mk 0 (n - 1) = Sym2.mk t (t + 1) := hte
  rw [Sym2.eq_iff] at hte'
  rcases hte' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- An edge disjoint from the closing edge sits in the shortened chain. -/
theorem disjoint_closing_iff {n t : ℕ} (hn : 3 ≤ n) (ht : t < n - 1) :
    Disjoint (Sym2.mk 0 (n - 1) : Sym2 ℕ).toFinset (unitEdge t).toFinset ↔
      1 ≤ t ∧ t < n - 2 := by
  rw [toFinset_unitEdge, Sym2.toFinset_mk_eq, Finset.disjoint_left]
  constructor
  · intro h
    have h0 : 0 ∉ ({t, t + 1} : Finset ℕ) := h (by simp)
    have h1 : n - 1 ∉ ({t, t + 1} : Finset ℕ) := h (by simp)
    simp only [mem_insert, mem_singleton, not_or] at h0 h1
    exact ⟨aux_one_le (fun h => h0.1 h.symm), aux_lt_pred ht (fun h => h1.2 h.symm)⟩
  · rintro ⟨h1, h2⟩ a ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    omega

/-! ### Bridging the cycle graph to a chain with one closing edge -/

theorem mem_edgePairs_cycleGraph {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)} :
    e ∈ edgePairs (cycleGraph n) ↔
      Sym2.map (Fin.val) e ∈ insert (Sym2.mk 0 (n - 1)) (chainEdgesFrom 0 (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := (mem_edgePairs (cycleGraph n)).mp h
    simp only [cycleGraph] at hab
    obtain ⟨hne, hcase⟩ := hab
    rw [Sym2.map_mk]
    have ha := a.isLt
    have hb := b.isLt
    rcases hcase with h1 | h1
    · have hle : Fin.val a + 1 ≤ n := ha
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hbval : Fin.val b = Fin.val a + 1 := by
          rw [← h1, Nat.mod_eq_of_lt hlt]
        rw [hbval, mem_insert]
        refine Or.inr (unitEdge_mem_chainEdgesFrom.mpr ⟨Nat.zero_le _, ?_⟩)
        show Fin.val a < 0 + (n - 1)
        exact aux_lt_pred_zero hlt
      · have hbval : Fin.val b = 0 := by
          rw [← h1, heq, Nat.mod_self]
        have hav : Fin.val a = n - 1 := aux_eq_pred heq
        rw [hbval, hav, mem_insert]
        exact Or.inl Sym2.eq_swap
    · have hle : Fin.val b + 1 ≤ n := hb
      rcases lt_or_eq_of_le hle with hlt | heq
      · have haval : Fin.val a = Fin.val b + 1 := by
          rw [← h1, Nat.mod_eq_of_lt hlt]
        have hstep : Sym2.mk (Fin.val b + 1) (Fin.val b) = unitEdge (Fin.val b) := by
          rw [unitEdge]
          exact Sym2.eq_swap
        rw [haval, hstep, mem_insert]
        refine Or.inr (unitEdge_mem_chainEdgesFrom.mpr ⟨Nat.zero_le _, ?_⟩)
        show Fin.val b < 0 + (n - 1)
        exact aux_lt_pred_zero hlt
      · have haval : Fin.val a = 0 := by
          rw [← h1, heq, Nat.mod_self]
        have hbval : Fin.val b = n - 1 := aux_eq_pred heq
        rw [haval, hbval, mem_insert]
        exact Or.inl rfl
  · intro h
    rw [mem_insert] at h
    rcases h with hc | hch
    · have h1 : 0 ∈ Sym2.map (Fin.val) e := by rw [hc]; exact Sym2.mem_mk_left 0 (n - 1)
      have h2 : n - 1 ∈ Sym2.map (Fin.val) e := by rw [hc]; exact Sym2.mem_mk_right 0 (n - 1)
      rw [Sym2.mem_map] at h1 h2
      obtain ⟨a, ha, hta⟩ := h1
      obtain ⟨b, hb, htb⟩ := h2
      have hne : a ≠ b := by
        intro hab
        have hz : (0 : ℕ) = n - 1 := by rw [← hta, ← htb, hab]
        have hle : n ≤ 1 := Nat.sub_eq_zero_iff_le.mp hz.symm
        exact absurd (le_trans hn hle) (by decide)
      have heq : e = Sym2.mk a b := (Sym2.mem_and_mem_iff hne).mp ⟨ha, hb⟩
      rw [heq]
      refine (mem_edgePairs (cycleGraph n)).mpr ⟨a, b, ?_, rfl⟩
      simp only [cycleGraph]
      refine ⟨hne, Or.inr ?_⟩
      have hb1 : Fin.val b + 1 = n := aux_succ_pred htb hn1
      show (Fin.val b + 1) % n = Fin.val a
      rw [hb1, Nat.mod_self]
      exact hta.symm
    · obtain ⟨t, ht, hte⟩ := mem_chainEdgesFrom_zero.mp hch
      have ht1 : t ∈ Sym2.map (Fin.val) e := by rw [hte]; exact unitEdge_mem_self t
      have ht2 : t + 1 ∈ Sym2.map (Fin.val) e := by rw [hte]; exact succ_mem_unitEdge t
      rw [Sym2.mem_map] at ht1 ht2
      obtain ⟨a, ha, hta⟩ := ht1
      obtain ⟨b, hb, htb⟩ := ht2
      have hne : a ≠ b := by
        intro hab
        rw [hab] at hta
        omega
      have heq : e = Sym2.mk a b := (Sym2.mem_and_mem_iff hne).mp ⟨ha, hb⟩
      rw [heq]
      refine (mem_edgePairs (cycleGraph n)).mpr ⟨a, b, ?_, rfl⟩
      simp only [cycleGraph]
      refine ⟨hne, Or.inl ?_⟩
      show (Fin.val a + 1) % n = Fin.val b
      rw [htb, hta]
      exact Nat.mod_eq_of_lt (aux_lt_succ_lt ht)

theorem edgePairs_cycleGraph_eq (n : ℕ) (hn : 3 ≤ n) :
    edgePairs (cycleGraph n) =
      insert (closingEdge n (by omega)) (edgePairs (pathGraph n)) := by
  have hn1 : 1 ≤ n := by omega
  have hmapc : Sym2.map (Fin.val) (closingEdge n hn1) = Sym2.mk 0 (n - 1) := by
    rw [closingEdge, Sym2.map_mk]
  have hinj : Function.Injective (Sym2.map (Fin.val : Fin n → ℕ)) :=
    Sym2.map.injective Fin.val_injective
  have hclose : ∀ e : Sym2 (Fin n),
      (e = closingEdge n hn1 ↔ Sym2.map (Fin.val) e = Sym2.mk 0 (n - 1)) := by
    intro e
    rw [← hmapc, hinj.eq_iff]
  ext e
  rw [mem_edgePairs_cycleGraph hn]
  rw [mem_insert]
  rw [mem_insert]
  rw [hclose e]
  rw [mem_edgePairs_pathGraph]

/-! ### Splitting the matchings of a chain with one extra closing edge -/

theorem powerset_insert_closing_card (n : ℕ) (hn : 3 ≤ n) :
    (((insert (Sym2.mk 0 (n - 1)) (chainEdgesFrom 0 (n - 1))).powerset).filter
        EdgeDisjoint).card
      = chainMatchFrom 0 (n - 1) + chainMatchFrom 1 (n - 3) := by
  have hset : ((chainEdgesFrom 0 (n - 1)).powerset.filter
        (fun M => EdgeDisjoint (insert (Sym2.mk 0 (n - 1)) M)))
      = (chainEdgesFrom 1 (n - 3)).powerset.filter EdgeDisjoint := by
    ext M
    rw [mem_filter, mem_filter, mem_powerset, mem_powerset]
    constructor
    · rintro ⟨hsub, hD⟩
      have hc : Sym2.mk 0 (n - 1) ∉ M := fun h => closingEdge_notMem_chain n hn (hsub h)
      rw [edgeDisjoint_insert hc] at hD
      refine ⟨?_, hD.1⟩
      intro e he
      obtain ⟨t, ht, rfl⟩ := mem_chainEdgesFrom_zero.mp (hsub he)
      obtain ⟨h1, h2⟩ := (disjoint_closing_iff hn ht).mp (hD.2 _ he)
      exact (mem_chainEdgesFrom_one hn).mpr ⟨t, h1, h2, rfl⟩
    · rintro ⟨hsub, hD⟩
      have hc : Sym2.mk 0 (n - 1) ∉ M := by
        intro h
        obtain ⟨t, h1, h2, hte⟩ := (mem_chainEdgesFrom_one hn).mp (hsub h)
        exact closingEdge_notMem_chain n hn (mem_chainEdgesFrom_zero.mpr ⟨t, by omega, hte⟩)
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨t, h1, h2, rfl⟩ := (mem_chainEdgesFrom_one hn).mp (hsub he)
        exact mem_chainEdgesFrom_zero.mpr ⟨t, by omega, rfl⟩
      · rw [edgeDisjoint_insert hc]
        refine ⟨hD, ?_⟩
        intro e he
        obtain ⟨t, h1, h2, rfl⟩ := (mem_chainEdgesFrom_one hn).mp (hsub he)
        exact (disjoint_closing_iff hn (by omega)).mpr ⟨h1, h2⟩
  have hdisj : Disjoint ((chainEdgesFrom 0 (n - 1)).powerset.filter EdgeDisjoint)
      (((chainEdgesFrom 0 (n - 1)).powerset.image (insert (Sym2.mk 0 (n - 1)))).filter
        EdgeDisjoint) := by
    rw [Finset.disjoint_left]
    intro M hM hM'
    rw [mem_filter, mem_powerset] at hM
    rw [mem_filter, mem_image] at hM'
    obtain ⟨⟨M', hM', rfl⟩, _⟩ := hM'
    exact closingEdge_notMem_chain n hn (hM.1 (mem_insert_self _ _))
  rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have h1 : ((chainEdgesFrom 0 (n - 1)).powerset.filter EdgeDisjoint).card
      = chainMatchFrom 0 (n - 1) := rfl
  have h2 : (((chainEdgesFrom 0 (n - 1)).powerset.image
        (insert (Sym2.mk 0 (n - 1)))).filter EdgeDisjoint).card
      = chainMatchFrom 1 (n - 3) := by
    have hinjOn : Set.InjOn (fun M : Finset (Sym2 ℕ) => insert (Sym2.mk 0 (n - 1)) M)
        ↑((chainEdgesFrom 0 (n - 1)).powerset.filter
          (fun M => EdgeDisjoint (insert (Sym2.mk 0 (n - 1)) M))) := by
      intro M hM M' hM' heq
      rw [mem_coe, mem_filter, mem_powerset] at hM hM'
      have hc : Sym2.mk 0 (n - 1) ∉ M := fun h => closingEdge_notMem_chain n hn (hM.1 h)
      have hc' : Sym2.mk 0 (n - 1) ∉ M' := fun h => closingEdge_notMem_chain n hn (hM'.1 h)
      calc M = (insert (Sym2.mk 0 (n - 1)) M).erase (Sym2.mk 0 (n - 1)) :=
            (Finset.erase_insert hc).symm
        _ = (insert (Sym2.mk 0 (n - 1)) M').erase (Sym2.mk 0 (n - 1)) := by
            exact congrArg (fun t => t.erase (Sym2.mk 0 (n - 1))) heq
        _ = M' := Finset.erase_insert hc'
    have hcard : (((chainEdgesFrom 0 (n - 1)).powerset.filter
        (fun M => EdgeDisjoint (insert (Sym2.mk 0 (n - 1)) M))).image
          (insert (Sym2.mk 0 (n - 1)))).card
        = ((chainEdgesFrom 0 (n - 1)).powerset.filter
          (fun M => EdgeDisjoint (insert (Sym2.mk 0 (n - 1)) M))).card := by
      exact Finset.card_image_of_injOn (H := hinjOn)
    rw [Finset.filter_image, hcard]
    exact congrArg Finset.card hset
  rw [h1, h2]

/-- The Hosoya index of the cycle `C_n` in terms of chain matching counts. -/
theorem hosoyaIndex_cycleGraph_eq (n : ℕ) (hn : 3 ≤ n) :
    hosoyaIndex (cycleGraph n) = chainMatchFrom 0 (n - 1) + chainMatchFrom 1 (n - 3) := by
  have hn1 : 1 ≤ n := by omega
  rw [hosoyaIndex_eq_filter]
  have hcongr :
      ((univ : Finset (Finset (Sym2 (Fin n)))).filter
          (fun M => M ⊆ edgePairs (cycleGraph n) ∧ EdgeDisjoint M))
        = ((univ : Finset (Finset (Sym2 (Fin n)))).filter
          (fun M => (∀ e ∈ M,
            Sym2.map (Fin.val) e ∈ insert (Sym2.mk 0 (n - 1)) (chainEdgesFrom 0 (n - 1))) ∧
            EdgeDisjoint M)) := by
    refine Finset.filter_congr ?_
    intro M _
    rw [Finset.subset_iff]
    constructor
    · rintro ⟨hsub, hD⟩
      exact ⟨fun e he => mem_edgePairs_cycleGraph hn |>.mp (hsub he), hD⟩
    · rintro ⟨hsub, hD⟩
      exact ⟨fun x hx => mem_edgePairs_cycleGraph hn |>.mpr (hsub x hx), hD⟩
  rw [hcongr]
  rw [card_matchings_transport (insert (Sym2.mk 0 (n - 1)) (chainEdgesFrom 0 (n - 1))) ?_]
  · exact powerset_insert_closing_card n hn
  · intro e he
    rw [mem_insert] at he
    rcases he with rfl | he
    · exact ⟨closingEdge n hn1, by rw [closingEdge, Sym2.map_mk]⟩
    · obtain ⟨t, ht, rfl⟩ := mem_chainEdgesFrom_zero.mp he
      have ht1 : t < n := by omega
      have ht2 : t + 1 < n := by omega
      exact ⟨Sym2.mk ⟨t, ht1⟩ ⟨t + 1, ht2⟩, by rw [Sym2.map_mk, unitEdge]⟩

/-- `Z(C_n) = F_{n+1} + F_{n-1}`. -/
theorem hosoyaIndex_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    hosoyaIndex (cycleGraph n) = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  rw [hosoyaIndex_cycleGraph_eq n hn, chainMatchFrom_eq_fib, chainMatchFrom_eq_fib]
  have h1 : n - 1 + 2 = n + 1 := by omega
  have h2 : n - 3 + 2 = n - 1 := by omega
  rw [h1, h2]

/-- `Z(C_n) = L_n` for the Lucas sequence `L_n = F_{n-1} + F_{n+1}`. -/
theorem hosoyaIndex_cycleGraph_lucas (n : ℕ) (hn : 3 ≤ n) :
    hosoyaIndex (cycleGraph n) = lucas n := by
  rw [hosoyaIndex_cycleGraph n hn, lucas, Nat.add_comm]

end Hosoya
