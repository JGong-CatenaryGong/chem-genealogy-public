/-
  Public theorem statements for TH-000147.

  The proofs are in `Proofs.MatrixTree`, `Proofs.Weighted`, and
  `Proofs.Spectral`.  The declarations here fix the exact connected-graph scope
  used by the Theory Card and expose the three equivalent enumeration formulas.
-/
import Proofs.Spectral

namespace MatrixTree

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected-graph determinant form of the Matrix–Tree theorem. -/
theorem matrix_tree_determinant (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hG : G.Connected) (v : V) :
    (spanningTreeCount G : ℝ) = (reducedLaplacian G v).det :=
  matrix_tree_real G v

/-- Connected-graph eigenvalue form of the Matrix–Tree theorem. -/
theorem matrix_tree_eigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    (spanningTreeCount G : ℝ) =
      (1 / (Fintype.card V : ℝ)) *
        ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ : Fin (Fintype.card V)),
          lapEigenvalues G i :=
  matrix_tree_spectral G hG

/-- Reduced weighted Laplacian used in the weighted statement. -/
noncomputable def reducedWeightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : V) : Matrix {u // u ≠ v} {u // u ≠ v} ℝ :=
  (weightedLapMatrix G w).submatrix Subtype.val Subtype.val

/-- Nonnegative-weighted determinant form of the Matrix–Tree theorem. -/
theorem weighted_matrix_tree_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hG : G.Connected) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (v : V) :
    weightedSpanningTreeSum G w = (reducedWeightedLaplacian G w v).det :=
  weighted_matrix_tree G w hw v

/-- Non-triviality check: connectivity makes every reduced Laplacian cofactor
strictly positive, since a connected finite graph has a spanning tree. -/
theorem reducedLaplacian_det_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) : 0 < (reducedLaplacian G v).det := by
  classical
  rw [← matrix_tree_determinant G hG v]
  have hpos : 0 < spanningTreeCount G := by
    obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
    have hne : Nonempty {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := ⟨⟨T, hle, hT⟩⟩
    simpa [spanningTreeCount, Nat.card_eq_fintype_card] using
      (Fintype.card_pos_iff.mpr hne)
  exact_mod_cast hpos

end MatrixTree
