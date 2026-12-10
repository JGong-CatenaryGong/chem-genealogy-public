/-
Formalization package for TH-000148 (PFAFF).
Machine-checkable card layer for Kasteleyn orientation and perfect-matching enumeration.
-/
import Proofs

namespace PFAFF
namespace Card

/-! ## Determinant identity for Pfaffian-orientation matrices -/

/-- Two-dimensional Pfaffian identity: the determinant of a skew 2 x 2 matrix is a square. -/
theorem card_det_sq_pfaffian2 (A : Mat 2) (h : IsSkew A) : A.det = (pfaffian2 A) ^ 2 :=
  pfaffian2_sq_eq_det A h

/-- Four-dimensional Pfaffian identity: the determinant of a skew 4 x 4 matrix is a square. -/
theorem card_det_sq_pfaffian4 (A : Mat 4) (h : IsSkew A) : A.det = (pfaffian4 A) ^ 2 :=
  pfaffian4_sq_eq_det A h

/-- Skew matrices of odd size are singular, so the matching count vanishes there. -/
theorem card_odd_vanishing {n : ℕ} (hn : Odd n) (A : Mat n) (h : IsSkew A) : A.det = 0 :=
  det_eq_zero_of_odd A hn h

/-! ## The four-cycle instance -/

/-- The face-sign (Kasteleyn) condition holds for the displayed orientation of the 4-cycle. -/
theorem card_c4_kasteleyn_orientation : IsKasteleyn [faceC4] C4 := C4_isKasteleyn

/-- The number of perfect matchings of the 4-cycle is two. -/
theorem card_c4_count : K c4Edges = 2 := K_C4

/-- Kasteleyn determinant identity for the 4-cycle: det of the signed adjacency matrix
equals the square of the number of perfect matchings. -/
theorem card_c4_determinant_square : C4.det = (K c4Edges : ℤ) ^ 2 := kasteleyn_C4

/-- Kasteleyn determinant identity for the graph with a single edge. -/
theorem card_single_edge_square : singleEdge.det = (K s2Edges : ℤ) ^ 2 :=
  kasteleyn_single_edge

/-! ## Main card theorem -/

/-- Kasteleyn orientation and perfect-matching enumeration: the determinant identity
for the four-cycle, the Kasteleyn face condition on its single face, the Pfaffian square
identity in dimension four, and the vanishing of determinants of odd-dimensional skew
matrices. -/
theorem card_kasteleyn :
    C4.det = (K c4Edges : ℤ) ^ 2 ∧ IsKasteleyn [faceC4] C4 ∧
      (∀ A : Mat 4, IsSkew A → A.det = (pfaffian4 A) ^ 2) ∧
      (∀ (n : ℕ) (A : Mat n), Odd n → IsSkew A → A.det = 0) :=
  ⟨kasteleyn_C4, C4_isKasteleyn, fun A h => pfaffian4_sq_eq_det A h,
    fun n A hn h => det_eq_zero_of_odd A hn h⟩

/-- Nondegeneracy witness: the Pfaffian of the 4-cycle matrix is nonzero, so the
determinant identity is not vacuous there. -/
theorem witness_pfaffian4_C4 : pfaffian4 C4 = -2 := C4_pfaffian

/-- Nondegeneracy witness for the odd-dimensional case: an explicit 3 x 3 skew matrix
with nonzero entries has zero determinant. -/
theorem witness_odd_three :
    (!![(0 : ℤ), 1, 2; -1, 0, 3; -2, -3, 0] : Mat 3).det = 0 := by
  simp [Matrix.det_fin_three]

end Card
end PFAFF
