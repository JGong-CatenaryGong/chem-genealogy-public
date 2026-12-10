import Definitions

/-!
# Proofs of the edge-cut decomposition

The proof has three parts: a deleted bridge separates every vertex into one of its two
endpoint sides; a tree path uses an edge exactly when its endpoints are separated by that
edge; and the number of unordered crossing pairs is the product of the two side sizes.
-/

namespace Wiener

open scoped BigOperators
open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- A walk to one endpoint of a bridge can avoid the bridge, or else ends on the other side. -/
lemma reachable_endpoint_side_of_walk {G : SimpleGraph V} {a b v : V}
    (hb : ¬ (G.deleteEdges {s(a, b)}).Reachable a b)
    (p : G.Walk v a) :
    (G.deleteEdges {s(a, b)}).Reachable v a ∨
      (G.deleteEdges {s(a, b)}).Reachable v b := by
  induction p with
  | nil => exact Or.inl (.refl _)
  | @cons u w a hadj p ih =>
    rcases ih hb with ih | ih
    · by_cases he : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hb ih.symm).elim
        · exact Or.inr (.refl _)
      · exact Or.inl ((deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩).reachable.trans ih)
    · by_cases he : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (.refl _)
        · exact (hb ih).elim
      · exact Or.inr ((deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩).reachable.trans ih)

/-- Every vertex lies on one of the two sides of a deleted bridge in a tree. -/
lemma reachable_endpoint_side {G : SimpleGraph V} (hG : G.IsTree) {a b : V}
    (hab : G.Adj a b) (v : V) :
    (G.deleteEdges {s(a, b)}).Reachable v a ∨
      (G.deleteEdges {s(a, b)}).Reachable v b := by
  apply reachable_endpoint_side_of_walk (G := G) (v := v)
  · exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hab)
  · exact (hG.connected v a).some

/-- Deleting a tree edge leaves exactly two connected components. -/
lemma card_connectedComponent_deleteEdges_eq_two {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent = 2 := by
  let H := G.deleteEdges {s(a, b)}
  rw [Nat.card_eq_two_iff' (H.connectedComponentMk a)]
  refine ⟨H.connectedComponentMk b, ?_, ?_⟩
  · intro heq
    have hreach : H.Reachable a b := ConnectedComponent.exact heq.symm
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hab)) hreach
  · intro c hc
    induction c using ConnectedComponent.ind with
    | h v =>
      rcases reachable_endpoint_side hG hab v with hv | hv
      · exact (hc (ConnectedComponent.sound hv)).elim
      · exact ConnectedComponent.sound hv

/-- Not lying on the first endpoint side is equivalent to lying on the second side. -/
lemma not_mem_side_iff_reachable_other {G : SimpleGraph V} (hG : G.IsTree) {a b : V}
    (hab : G.Adj a b) {v : V} :
    v ∉ (endpointSide G a b) ↔
      (G.deleteEdges {s(a, b)}).Reachable v b := by
  classical
  have hb : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hab)
  constructor
  · intro h
    rcases reachable_endpoint_side hG hab v with hv | hv
    · exact (h (by simp [hv])).elim
    · exact hv
  · intro hv hmem
    have hva : (G.deleteEdges {s(a, b)}).Reachable v a := by simpa using hmem
    exact hb (hva.symm.trans hv)

/-- For a tree edge, deletion separates two vertices exactly when they lie on opposite sides. -/
lemma separated_iff_crossing_side {G : SimpleGraph V} (hG : G.IsTree) {a b : V}
    (hab : G.Adj a b) (u v : V) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable u v ↔
      ((u ∈ endpointSide G a b ∧
          v ∉ endpointSide G a b) ∨
       (u ∉ endpointSide G a b ∧
          v ∈ endpointSide G a b)) := by
  classical
  have hb : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hab)
  constructor
  · intro hsep
    rcases reachable_endpoint_side hG hab u with hu | hu <;>
      rcases reachable_endpoint_side hG hab v with hv | hv
    · exact (hsep (hu.trans hv.symm)).elim
    · exact Or.inl ⟨by simp [hu],
        (not_mem_side_iff_reachable_other hG hab).mpr hv⟩
    · exact Or.inr ⟨(not_mem_side_iff_reachable_other hG hab).mpr hu,
        by simp [hv]⟩
    · exact (hsep (hu.trans hv.symm)).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have hua : (G.deleteEdges {s(a, b)}).Reachable u a := by simpa using hu
      have hvb : (G.deleteEdges {s(a, b)}).Reachable v b :=
        (not_mem_side_iff_reachable_other hG hab).mp hv
      intro hreach
      exact hb (hua.symm.trans (hreach.trans hvb))
    · have hub : (G.deleteEdges {s(a, b)}).Reachable u b :=
        (not_mem_side_iff_reachable_other hG hab).mp hu
      have hva : (G.deleteEdges {s(a, b)}).Reachable v a := by simpa using hv
      intro hreach
      exact hb (hva.symm.trans (hreach.symm.trans hub))

/-- A path in a tree uses an edge exactly when deleting that edge separates its endpoints. -/
lemma mem_path_edges_iff_separated {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (e : Sym2 V) :
    e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable u v := by
  obtain ⟨a, b⟩ := e
  classical
  constructor
  · intro hep hreach
    obtain ⟨q, hq⟩ := (reachable_deleteEdges_iff_exists_walk (v := a) (w := b)).mp hreach
    haveI : Subsingleton (G.Path u v) := hG.isAcyclic.subsingleton_path u v
    have hpaths : q.toPath = (⟨p, hp⟩ : G.Path u v) :=
      Subsingleton.elim q.toPath ⟨p, hp⟩
    have hqval : (q.toPath : G.Walk u v) = p := congrArg Subtype.val hpaths
    have heq : s(a, b) ∈ (q.toPath : G.Walk u v).edges := hqval.symm ▸ hep
    exact hq (q.edges_toPath_subset_edges heq)
  · intro hsep
    exact p.mem_edges_of_not_reachable_deleteEdges hsep

/-- Distance is the number of deleted edges that separate its endpoints. -/
lemma dist_eq_sum_separated {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (u v : V) :
    G.dist u v = ∑ e ∈ G.edgeFinset, separatedIndicator G e u v := by
  classical
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist u v
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  calc
    G.dist u v = p.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges, hlen]
    _ = ∑ e ∈ p.edges.toFinset, 1 := Finset.card_eq_sum_ones _
    _ = ∑ e ∈ p.edges.toFinset,
        if e ∈ p.edges.toFinset then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [he]
    _ = ∑ e ∈ G.edgeFinset,
        if e ∈ p.edges.toFinset then 1 else 0 := by
      apply Finset.sum_subset hsub
      intro e he hnot
      simp [hnot]
    _ = ∑ e ∈ G.edgeFinset, separatedIndicator G e u v := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [separatedIndicator, List.mem_toFinset,
        mem_path_edges_iff_separated hG p hp e]

lemma orientPair_mem_unorderedPairs {S : Finset V} {p : V × V}
    (hp : p.1 ∈ S ∧ p.2 ∈ Sᶜ) : orientPair p ∈ unorderedPairs := by
  have hne : p.1 ≠ p.2 := by
    intro h
    exact (Finset.mem_compl.mp hp.2) (h ▸ hp.1)
  unfold orientPair
  split_ifs with hlt
  · exact mem_unorderedPairs.mpr ⟨hne, hlt⟩
  · exact mem_unorderedPairs.mpr ⟨hne.symm,
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩

lemma orientPair_mem_crossingPairs {S : Finset V} {p : V × V}
    (hp : p ∈ S ×ˢ Sᶜ) : orientPair p ∈ crossingPairs S := by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  have h2' : p.2 ∉ S := Finset.mem_compl.mp h2
  apply mem_crossingPairs.mpr
  refine ⟨orientPair_mem_unorderedPairs ⟨h1, h2⟩, ?_⟩
  unfold orientPair
  split_ifs <;> simp [h1, h2']

lemma orientPair_injOn (S : Finset V) :
    Set.InjOn orientPair (↑(S ×ˢ Sᶜ) : Set (V × V)) := by
  intro p hp q hq heq
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  have hnp : p.1 ≠ p.2 := by
    intro h
    exact (Finset.mem_compl.mp hp2) (h ▸ hp1)
  have hnq : q.1 ≠ q.2 := by
    intro h
    exact (Finset.mem_compl.mp hq2) (h ▸ hq1)
  unfold orientPair at heq
  split_ifs at heq with hp_lt hq_lt
  · cases heq
    rfl
  · have h1 : p.1 = q.2 := congrArg Prod.fst heq
    have h2 : p.2 = q.1 := congrArg Prod.snd heq
    have hnot : p.1 ∉ S := by rw [h1]; exact Finset.mem_compl.mp hq2
    exact (hnot hp1).elim
  · have h1 : q.1 = p.2 := congrArg Prod.fst heq.symm
    rw [h1] at hq1
    exact ((Finset.mem_compl.mp hp2) hq1).elim
  · have h1 : p.1 = q.1 := congrArg Prod.snd heq
    have h2 : p.2 = q.2 := congrArg Prod.fst heq
    exact Prod.ext h1 h2

lemma crossingPairs_surj {S : Finset V} {p : V × V}
    (hp : p ∈ crossingPairs S) :
    ∃ q ∈ S ×ˢ Sᶜ, orientPair q = p := by
  rcases mem_crossingPairs.mp hp with ⟨hup, hcross⟩
  rcases mem_unorderedPairs.mp hup with ⟨hne, hlt⟩
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(p.1, p.2), Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h2⟩, ?_⟩
    simp [orientPair, hlt]
  · refine ⟨(p.2, p.1), Finset.mem_product.mpr ⟨h2, Finset.mem_compl.mpr h1⟩, ?_⟩
    simp [orientPair, not_lt_of_gt hlt]

/-- The number of unordered pairs crossing a finset cut is the product of its side sizes. -/
lemma card_crossingPairs (S : Finset V) :
    (crossingPairs S).card = S.card * Sᶜ.card := by
  rw [← Finset.card_product]
  symm
  exact Finset.card_bij (fun p _ => orientPair p)
    (fun p hp => orientPair_mem_crossingPairs hp)
    (fun p hp q hq h => orientPair_injOn S hp hq h)
    (fun p hp => by
      rcases crossingPairs_surj hp with ⟨q, hq, heq⟩
      exact ⟨q, hq, heq⟩)

/-- Summing the separation indicator over unordered pairs gives the edge contribution. -/
lemma sum_separatedIndicator_eq_edgeContribution {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (∑ p ∈ unorderedPairs, separatedIndicator G e p.1 p.2) = edgeContribution G e := by
  classical
  let a := e.out.1
  let b := e.out.2
  have hEq : s(a, b) = e := Sym2.mk_fst_out_snd_out e
  have hab : G.Adj a b := by
    apply G.mem_edgeSet.mp
    simpa only [hEq] using (G.mem_edgeFinset.mp he)
  have hside : cutSide G e = endpointSide G a b := by
    simp only [cutSide, endpointSide, a, b, hEq]
  have hsep (u v : V) : ¬ (G.deleteEdges {e}).Reachable u v ↔
      ((u ∈ cutSide G e ∧ v ∉ cutSide G e) ∨
       (u ∉ cutSide G e ∧ v ∈ cutSide G e)) := by
    simpa only [Separated, hside, hEq] using
      (separated_iff_crossing_side hG hab u v)
  calc
    (∑ p ∈ unorderedPairs, separatedIndicator G e p.1 p.2) =
        ∑ p ∈ unorderedPairs, if Separated G e p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold separatedIndicator Separated
      split_ifs <;> rfl
    _ = (unorderedPairs.filter (Separated G e)).card := Finset.sum_boole _ _
    _ = (crossingPairs (cutSide G e)).card := by
      congr 1
      ext p
      simp only [Finset.mem_filter, mem_crossingPairs]
      rw [show Separated G e p ↔
        ((p.1 ∈ cutSide G e ∧ p.2 ∉ cutSide G e) ∨
         (p.1 ∉ cutSide G e ∧ p.2 ∈ cutSide G e)) from hsep p.1 p.2]
    _ = (cutSide G e).card * (cutSide G e)ᶜ.card := card_crossingPairs _
    _ = edgeContribution G e := (edgeContribution_eq_cutSize_mul_compl G e).symm

/-- Exactly `n_e * (N - n_e)` unordered pairs are separated by a tree edge. -/
lemma card_separatedPairs_eq_edgeContribution {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (separatedPairs G e).card = edgeContribution G e := by
  classical
  let a := e.out.1
  let b := e.out.2
  have hEq : s(a, b) = e := Sym2.mk_fst_out_snd_out e
  have hab : G.Adj a b := by
    apply G.mem_edgeSet.mp
    simpa only [hEq] using (G.mem_edgeFinset.mp he)
  have hside : cutSide G e = endpointSide G a b := by
    simp only [cutSide, endpointSide, a, b, hEq]
  have hsep (u v : V) : Separated G e (u, v) ↔
      ((u ∈ cutSide G e ∧ v ∉ cutSide G e) ∨
       (u ∉ cutSide G e ∧ v ∈ cutSide G e)) := by
    simpa only [Separated, hside, hEq] using
      (separated_iff_crossing_side hG hab u v)
  have hfilter : separatedPairs G e = crossingPairs (cutSide G e) := by
    ext p
    simp only [separatedPairs, Finset.mem_filter, mem_crossingPairs]
    rw [hsep p.1 p.2]
  rw [hfilter, card_crossingPairs]
  exact (edgeContribution_eq_cutSize_mul_compl G e).symm

end

end Wiener
