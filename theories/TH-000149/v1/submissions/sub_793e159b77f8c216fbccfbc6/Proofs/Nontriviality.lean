import Statements

/-!
# Concrete non-vacuity checks

The three-vertex path is a finite tree with Wiener index $4$.  Its two edge-cut
contributions are $2$ and $2$, so both sides of the primary identity are nonzero.
-/

namespace Wiener

open scoped BigOperators
open SimpleGraph

/-- The three unordered pairs of the three-vertex path. -/
lemma unorderedPairs_finThree : (unorderedPairs : Finset (Fin 3 × Fin 3)) =
    {(0, 1), (0, 2), (1, 2)} := by
  decide

lemma pathGraph_three_dist_zero_one : (pathGraph 3).dist (0 : Fin 3) 1 = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  simp [SimpleGraph.pathGraph_adj]

lemma pathGraph_three_dist_one_two : (pathGraph 3).dist (1 : Fin 3) 2 = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  simp [SimpleGraph.pathGraph_adj]

lemma pathGraph_three_dist_zero_two : (pathGraph 3).dist (0 : Fin 3) 2 = 2 := by
  have hconn : (pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hne : (0 : Fin 3) ≠ 2 := by decide
  have hnadj : ¬ (pathGraph 3).Adj 0 2 := by
    simp [SimpleGraph.pathGraph_adj]
  have hgt := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hle : (pathGraph 3).dist 0 2 ≤ 2 := by
    have h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [SimpleGraph.pathGraph_adj]
    let p : (pathGraph 3).Walk (0 : Fin 3) 2 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)
    simpa [p] using SimpleGraph.dist_le p
  omega

/-- Direct evaluation of the Wiener index on the three-vertex path. -/
theorem pathGraph_three_wiener : wienerIndex (pathGraph 3) = 4 := by
  rw [wienerIndex, unorderedPairs_finThree]
  simp [pathGraph_three_dist_zero_one, pathGraph_three_dist_zero_two,
    pathGraph_three_dist_one_two]

/-- The edge-sum side of the primary identity has the same nonzero value. -/
theorem pathGraph_three_edge_sum :
    (∑ e ∈ (pathGraph 3).edgeFinset, edgeContribution (pathGraph 3) e) = 4 := by
  rw [← wiener_edge_cut_identity (pathGraph 3) (SimpleGraph.isTree_pathGraph_add_one 2)]
  exact pathGraph_three_wiener

/-- The finite-tree model is inhabited. -/
theorem finiteTree_nonempty : Nonempty {G : SimpleGraph (Fin 3) // G.IsTree} :=
  ⟨⟨pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2⟩⟩

end Wiener
