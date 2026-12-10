import Proofs.Weighted
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace MatrixTree

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma winc_one (e : Sym2 V) (x : V) : winc (fun _ => 1) e x = (inc e x : ℝ) := by
  simp [winc]

lemma weightedLapMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLapMatrix G (fun _ => 1) = G.lapMatrix ℝ := by
  ext x y
  rw [weightedLapMatrix_eq_sum G (fun _ => 1) (fun _ => zero_le_one)]
  have h : (∑ e ∈ G.edgeFinset, winc (fun _ => 1) e x * winc (fun _ => 1) e y) =
      ((∑ e ∈ G.edgeFinset, inc e x * inc e y : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [winc_one, winc_one, Int.cast_mul]
  rw [h, ← lapMatrix_eq_sum]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply]

lemma weightedSpanningTreeSum_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedSpanningTreeSum G (fun _ => 1) =
      (Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} : ℝ) := by
  classical
  simp [weightedSpanningTreeSum, treeWeight, Nat.card_eq_fintype_card]

/-- Unweighted Matrix–Tree theorem over the real Laplacian. -/
theorem matrix_tree_real (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} : ℝ) =
      ((G.lapMatrix ℝ).submatrix (Subtype.val : {u // u ≠ v} → V) Subtype.val).det := by
  rw [← weightedSpanningTreeSum_one, ← weightedLapMatrix_one]
  exact weighted_matrix_tree G (fun _ => 1) (fun _ => zero_le_one) v

end MatrixTree
