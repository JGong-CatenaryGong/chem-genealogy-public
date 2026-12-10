import Proofs

/-!
# Statements

The primary result is the tree edge-cut identity.  It is proved by exchanging the finite
sums over unordered vertex pairs and edges, after identifying graph distance with the
number of edges whose deletion separates the pair.
-/

namespace Wiener

open scoped BigOperators
open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Wiener's edge-cut identity for a finite unweighted tree. -/
theorem wiener_edge_cut_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) :
    wienerIndex G = ∑ e ∈ G.edgeFinset, edgeContribution G e := by
  classical
  calc
    wienerIndex G = ∑ p ∈ unorderedPairs,
        ∑ e ∈ G.edgeFinset, separatedIndicator G e p.1 p.2 := by
      unfold wienerIndex
      apply Finset.sum_congr rfl
      intro p hp
      exact dist_eq_sum_separated hG p.1 p.2
    _ = ∑ e ∈ G.edgeFinset,
        ∑ p ∈ unorderedPairs, separatedIndicator G e p.1 p.2 := Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, edgeContribution G e := by
      apply Finset.sum_congr rfl
      intro e he
      exact sum_separatedIndicator_eq_edgeContribution hG he

/-- The disconnected-pair-free forest index is the sum of its component indices. -/
theorem forestIndex_eq_sum_componentWiener (G : SimpleGraph V) (_hG : G.IsAcyclic) :
    forestIndex G = ∑ c : G.ConnectedComponent, componentWiener G c := by
  classical
  unfold forestIndex componentWiener
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hreach : G.Reachable p.1 p.2
  · simp only [hreach, ite_true]
    symm
    have hcomp : G.connectedComponentMk p.1 = G.connectedComponentMk p.2 :=
      ConnectedComponent.eq.mpr hreach
    have hmem (c : G.ConnectedComponent) :
        p.1 ∈ c.supp ∧ p.2 ∈ c.supp ↔ c = G.connectedComponentMk p.1 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ((ConnectedComponent.mem_supp_iff _ _).mp h1).symm
      · intro hc
        subst c
        exact ⟨(ConnectedComponent.mem_supp_iff _ _).mpr rfl,
          (ConnectedComponent.mem_supp_iff _ _).mpr hcomp.symm⟩
    simp_rw [hmem]
    exact Fintype.sum_ite_eq' (G.connectedComponentMk p.1) (fun _ => G.dist p.1 p.2)
  · simp only [hreach, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    have hnot : ¬ (p.1 ∈ c.supp ∧ p.2 ∈ c.supp) := by
      rintro ⟨h1, h2⟩
      have hcomp : G.connectedComponentMk p.1 = G.connectedComponentMk p.2 :=
        ((ConnectedComponent.mem_supp_iff _ _).mp h1).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp h2).symm
      exact hreach (ConnectedComponent.eq.mp hcomp)
    exact if_neg hnot

end

end Wiener
