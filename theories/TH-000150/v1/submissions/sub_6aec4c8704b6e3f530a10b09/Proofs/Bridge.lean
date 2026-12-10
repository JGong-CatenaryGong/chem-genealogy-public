import Proofs.Transport

namespace Hosoya

open Finset

/-! ### Bridging the path graph to the edge-slot chain -/

theorem mem_edgePairs_pathGraph {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ edgePairs (pathGraph n) ↔ Sym2.map (Fin.val) e ∈ chainEdgesFrom 0 (n - 1) := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := (mem_edgePairs (pathGraph n)).mp h
    simp only [pathGraph] at hab
    rw [Sym2.map_mk]
    rcases hab with hab | hab
    · have hval : Sym2.mk (Fin.val a) (Fin.val b) = unitEdge (Fin.val a) := by
        rw [unitEdge, hab]
      rw [hval, unitEdge_mem_chainEdgesFrom]
      have := b.isLt
      omega
    · have hval : Sym2.mk (Fin.val a) (Fin.val b) = unitEdge (Fin.val b) := by
        rw [unitEdge, ← hab]
        exact Sym2.eq_swap
      rw [hval, unitEdge_mem_chainEdgesFrom]
      have := a.isLt
      omega
  · intro h
    obtain ⟨t, ht, hte⟩ := mem_chainEdgesFrom.mp h
    rw [Nat.zero_add] at hte
    have ht2 : t + 1 < n := by omega
    have h1 : t ∈ Sym2.map (Fin.val) e := by rw [hte]; exact unitEdge_mem_self t
    have h2 : t + 1 ∈ Sym2.map (Fin.val) e := by rw [hte]; exact succ_mem_unitEdge t
    rw [Sym2.mem_map] at h1 h2
    obtain ⟨a, ha, hta⟩ := h1
    obtain ⟨b, hb, htb⟩ := h2
    have hne : a ≠ b := by
      intro hab; rw [hab] at hta; omega
    have heq : e = Sym2.mk a b := (Sym2.mem_and_mem_iff hne).mp ⟨ha, hb⟩
    rw [heq]
    refine (mem_edgePairs (pathGraph n)).mpr ⟨a, b, ?_, rfl⟩
    simp only [pathGraph]
    omega

/-- The Hosoya index of `P_n` is the matching count of the `n - 1` consecutive edge slots. -/
theorem hosoyaIndex_pathGraph_eq (n : ℕ) :
    hosoyaIndex (pathGraph n) = chainMatchFrom 0 (n - 1) := by
  rw [hosoyaIndex_eq_filter, chainMatchFrom]
  have hcongr :
      ((univ : Finset (Finset (Sym2 (Fin n)))).filter
          (fun M => M ⊆ edgePairs (pathGraph n) ∧ EdgeDisjoint M))
        = ((univ : Finset (Finset (Sym2 (Fin n)))).filter
          (fun M => (∀ e ∈ M, Sym2.map (Fin.val) e ∈ chainEdgesFrom 0 (n - 1)) ∧
            EdgeDisjoint M)) := by
    refine Finset.filter_congr ?_
    intro M _
    rw [Finset.subset_iff]
    constructor
    · rintro ⟨hsub, hD⟩
      exact ⟨fun e he => mem_edgePairs_pathGraph.mp (hsub he), hD⟩
    · rintro ⟨hsub, hD⟩
      exact ⟨fun x hx => mem_edgePairs_pathGraph.mpr (hsub x hx), hD⟩
  rw [hcongr]
  exact card_matchings_transport (chainEdgesFrom 0 (n - 1)) (by
    intro e he
    obtain ⟨t, ht, hte⟩ := mem_chainEdgesFrom.mp he
    rw [Nat.zero_add] at hte
    rw [hte]
    have ht1 : t < n := by omega
    have ht2 : t + 1 < n := by omega
    exact ⟨Sym2.mk ⟨t, ht1⟩ ⟨t + 1, ht2⟩, by rw [Sym2.map_mk, unitEdge]⟩)

/-- `Z(P_n) = F_{n+1}`. -/
theorem hosoyaIndex_pathGraph (n : ℕ) : hosoyaIndex (pathGraph n) = Nat.fib (n + 1) := by
  cases n with
  | zero => rw [hosoyaIndex_pathGraph_eq, chainMatchFrom_zero, Nat.fib_one]
  | succ k =>
    rw [hosoyaIndex_pathGraph_eq, chainMatchFrom_eq_fib]
    congr 1

end Hosoya
