import Definitions
import Proofs
import Statements

/-!
# First-order reduced density matrix of a single Slater determinant

This entry module packages the card's single-determinant 1-RDM results.  The
kernel is the occupied-orbital outer-product sum of `DeterminantData.gamma`;
its diagonal is the electron density, it is Hermitian and positive as a
finite quadratic form, and the associated one-particle density operator is an
idempotent projection with the occupied orbitals as fixed directions.
-/

open scoped BigOperators

namespace SDRDM1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {X : Type*} {N : ℕ}

/-- Bundled main theorem for the single-determinant 1-RDM.

The hypotheses are exactly the card's setting: `D` carries `N > 0` occupied
orthonormal spin orbitals (real or complex via `RCLike 𝕜`).  The conclusions
state kernel Hermiticity, the diagonal-density identity with pointwise
nonnegativity, positivity of every finite quadratic form, idempotency of the
one-particle density operator, the occupation-one property of occupied
orbitals, and annihilation of directions orthogonal to all occupied orbitals. -/
theorem firstOrderReducedDensityMatrix_main
    (D : DeterminantData 𝕜 H X N) (_hN : 0 < N)
    (m : ℕ) (x : Fin m → X) (c : Fin m → 𝕜) :
    (∀ x y : X, D.gamma x y = star (D.gamma y x)) ∧
    (∀ x : X, D.gamma x x = ((D.density x : ℝ) : 𝕜)) ∧
    (∀ x : X, 0 ≤ D.density x) ∧
    (0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k * D.gamma (x j) (x k))) ∧
    D.densityOperator * D.densityOperator = D.densityOperator ∧
    (∀ i : Fin N, D.densityOperator (D.orbital i) = D.orbital i) ∧
    (∀ v : H, (∀ i : Fin N, inner 𝕜 (D.orbital i) v = 0) →
      D.densityOperator v = 0) := by
  refine ⟨gamma_hermitian D, gamma_diag_eq_density D, density_nonneg D, ?_,
    densityOperator_idempotent D, densityOperator_orbital D, ?_⟩
  · exact gamma_psd D m x c
  · exact densityOperator_eq_zero_of_orthogonal D

end SDRDM1
