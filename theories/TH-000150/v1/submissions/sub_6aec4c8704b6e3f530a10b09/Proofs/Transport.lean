import Proofs.Basic

namespace Hosoya

open Finset

/-! ### Transporting the matching count between `Fin n` graphs and `ℕ`-indexed chains -/

theorem edgeDisjoint_image_val {n : ℕ} {M : Finset (Sym2 (Fin n))} (hM : EdgeDisjoint M) :
    EdgeDisjoint (M.image (Sym2.map (Fin.val : Fin n → ℕ))) := by
  rw [edgeDisjoint_iff] at hM ⊢
  intro x hx y hy hxy
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨e', he', rfl⟩ := mem_image.mp hy
  have hne : e ≠ e' := fun h => hxy (by rw [h])
  have hdisj := hM e he e' he' hne
  rw [Finset.disjoint_left] at hdisj ⊢
  intro v hvx hvy
  rw [Sym2.mem_toFinset, Sym2.mem_map] at hvx hvy
  obtain ⟨u, hue, rfl⟩ := hvx
  obtain ⟨u', hue', hu'⟩ := hvy
  have huu : u = u' := Fin.val_injective hu'.symm
  subst huu
  exact hdisj (a := u) (by rwa [Sym2.mem_toFinset]) (by rwa [Sym2.mem_toFinset])

theorem edgeDisjoint_preimage_val {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : EdgeDisjoint S) :
    EdgeDisjoint (S.preimage (Sym2.map (Fin.val : Fin n → ℕ))
      (Sym2.map.injective Fin.val_injective).injOn) := by
  rw [edgeDisjoint_iff] at hS ⊢
  intro e he e' he' hne
  have hmem : Sym2.map (Fin.val) e ∈ S := mem_preimage.mp he
  have hmem' : Sym2.map (Fin.val) e' ∈ S := mem_preimage.mp he'
  have hfne : Sym2.map (Fin.val) e ≠ Sym2.map (Fin.val) e' :=
    fun h => hne (Sym2.map.injective Fin.val_injective h)
  have hdisj := hS _ hmem _ hmem' hfne
  rw [Finset.disjoint_left] at hdisj ⊢
  intro u hue hue'
  refine hdisj (a := Fin.val u) ?_ ?_
  · rw [Sym2.mem_toFinset]
    exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hue, rfl⟩
  · rw [Sym2.mem_toFinset]
    exact Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hue', rfl⟩

/-- Counting matchings commutes with reading off edge indices: a family of edges of a graph on
`Fin n` that maps into an explicit chain of `ℕ`-indexed edge slots is counted by the same number
as the chain itself. -/
theorem card_matchings_transport {n : ℕ} (E : Finset (Sym2 ℕ))
    (hE : ∀ e ∈ E, ∃ e' : Sym2 (Fin n), Sym2.map (Fin.val) e' = e) :
    ((univ : Finset (Finset (Sym2 (Fin n)))).filter
        (fun M => (∀ e ∈ M, Sym2.map (Fin.val) e ∈ E) ∧ EdgeDisjoint M)).card
      = (E.powerset.filter EdgeDisjoint).card := by
  have hinj : Function.Injective (Sym2.map (Fin.val : Fin n → ℕ)) :=
    Sym2.map.injective Fin.val_injective
  refine Finset.card_nbij' (fun M => M.image (Sym2.map (Fin.val : Fin n → ℕ)))
    (fun S => S.preimage (Sym2.map (Fin.val : Fin n → ℕ))
      (Sym2.map.injective Fin.val_injective).injOn) ?_ ?_ ?_ ?_
  · -- a matching is mapped to a matching of the chain
    intro M hM
    simp only [mem_filter, mem_univ, Finset.mem_coe, mem_powerset, true_and] at hM ⊢
    refine ⟨?_, edgeDisjoint_image_val hM.2⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact hM.1 e' he'
  · -- the inverse image of a matching is a matching
    intro S hS
    simp only [mem_filter, mem_univ, Finset.mem_coe, mem_powerset, true_and] at hS ⊢
    exact ⟨fun e he => hS.1 (mem_preimage.mp he), edgeDisjoint_preimage_val hS.2⟩
  · -- reading the indices and lifting them back is the identity
    intro M _
    ext e
    simp only [Finset.mem_preimage, Finset.mem_image]
    constructor
    · rintro ⟨e', he', heq⟩
      rwa [hinj heq] at he'
    · exact fun he => ⟨e, he, rfl⟩
  · -- lifting the indices and reading them back is the identity
    intro S hS
    simp only [mem_filter, mem_univ, Finset.mem_coe, mem_powerset, true_and] at hS
    ext y
    simp only [Finset.mem_preimage, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx⟩ := hE y (hS.1 hy)
      exact ⟨x, by rw [hx]; exact hy, hx⟩

end Hosoya
