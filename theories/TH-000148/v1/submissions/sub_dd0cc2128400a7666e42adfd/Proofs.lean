/-
Formalization package for TH-000148 (PFAFF).
Kasteleyn orientations and perfect-matching enumeration: proofs.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PFAFF

open Matrix

/-- Entrywise form of skew symmetry: `A j i = - A i j`. -/
theorem skew_entry {n : ℕ} {A : Mat n} (h : IsSkew A) (i j : Fin n) : A j i = - A i j := by
  have hh : Aᵀ i j = (-A) i j := congrFun (congrFun h i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using hh

/-- A skew-symmetric matrix has zero diagonal. -/
theorem skew_diag {n : ℕ} {A : Mat n} (h : IsSkew A) (i : Fin n) : A i i = 0 := by
  have h2 : A i i = - A i i := skew_entry h i i
  linarith

/-- Pfaffian identity in dimension two: `det A = (pfaffian2 A)^2`. -/
theorem pfaffian2_sq_eq_det (A : Mat 2) (h : IsSkew A) : A.det = (pfaffian2 A) ^ 2 := by
  have h00 : A 0 0 = 0 := skew_diag h 0
  have h11 : A 1 1 = 0 := skew_diag h 1
  have h10 : A 1 0 = - A 0 1 := skew_entry h 0 1
  rw [pfaffian2, Matrix.det_fin_two, h00, h11, h10]
  ring

/-- Pfaffian identity in dimension four: `det A = (pfaffian4 A)^2` for skew `A`. -/
theorem pfaffian4_sq_eq_det (A : Mat 4) (h : IsSkew A) : A.det = (pfaffian4 A) ^ 2 := by
  have h00 : A 0 0 = 0 := skew_diag h 0
  have h11 : A 1 1 = 0 := skew_diag h 1
  have h22 : A 2 2 = 0 := skew_diag h 2
  have h33 : A 3 3 = 0 := skew_diag h 3
  have h10 : A 1 0 = - A 0 1 := skew_entry h 0 1
  have h20 : A 2 0 = - A 0 2 := skew_entry h 0 2
  have h21 : A 2 1 = - A 1 2 := skew_entry h 1 2
  have h30 : A 3 0 = - A 0 3 := skew_entry h 0 3
  have h31 : A 3 1 = - A 1 3 := skew_entry h 1 3
  have h32 : A 3 2 = - A 2 3 := skew_entry h 2 3
  rw [pfaffian4]
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp only [h10, h20, h30, h21, h31, h32, h00, h11, h22, h33]
  ring

/-- Odd-dimensional skew-symmetric matrices are singular. -/
theorem det_eq_zero_of_odd {n : ℕ} (A : Mat n) (hn : Odd n) (h : IsSkew A) : A.det = 0 := by
  have h1 : A.det = (-A).det := by
    rw [← h, Matrix.det_transpose]
  rw [Matrix.det_neg] at h1
  simp only [Fintype.card_fin] at h1
  rw [hn.neg_one_pow] at h1
  linarith

/-- The 4-cycle has one clockwise edge on its face: the face-sign condition holds. -/
theorem faceC4_clockwise : clockwiseCount C4 faceC4 = 3 := by decide

/-- The signed adjacency matrix `C4` is a Kasteleyn orientation of the 4-cycle. -/
theorem C4_isKasteleyn : IsKasteleyn [faceC4] C4 := by decide

/-- Determinant of the 4-cycle signed adjacency matrix. -/
theorem C4_det : C4.det = 4 := by decide

/-- Value of the 4x4 Pfaffian on the 4-cycle. -/
theorem C4_pfaffian : pfaffian4 C4 = -2 := by decide

/-- The 4-cycle has exactly two perfect matchings. -/
theorem K_C4 : K c4Edges = 2 := by decide

/-- Determinant of the single-edge skew matrix. -/
theorem singleEdge_det : singleEdge.det = 1 := by decide

/-- Pfaffian of the single-edge skew matrix. -/
theorem singleEdge_pfaffian : pfaffian2 singleEdge = 1 := by decide

/-- The single-edge graph has exactly one perfect matching. -/
theorem K_singleEdge : K s2Edges = 1 := by decide

/-- Kasteleyn identity for the 4-cycle: `det = K^2`. -/
theorem kasteleyn_C4 : C4.det = (K c4Edges : ℤ) ^ 2 := by
  rw [C4_det, K_C4]
  norm_num

/-- Kasteleyn identity for a single edge: `det = K^2`. -/
theorem kasteleyn_single_edge : singleEdge.det = (K s2Edges : ℤ) ^ 2 := by
  rw [singleEdge_det, K_singleEdge]
  norm_num

/-- Relabelling symmetry: the determinant is invariant under a permutation of vertices. -/
theorem det_relabel {n : ℕ} (A : Mat n) (e : Fin n ≃ Fin n) :
    A.det = (Matrix.reindex e e A).det := by
  rw [Matrix.det_reindex_self]

end PFAFF
