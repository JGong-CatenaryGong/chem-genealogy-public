import Definitions
import Statements
import Proofs

/-!
# Linear-Response TDDFT Casida Equation and Hermitian Reduction (TH-000219)

This artifact formalizes the finite-dimensional real-linear-response Casida
eigenproblem

`[[A, B], [-B, -A]] (X, Y) = ω (X, Y)`

and its reduction to a Hermitian positive-definite problem.  If `A + B` and
`A - B` are positive definite, let `S = (A - B)^{1/2}` be the canonical
positive square root.  The main theorem `TDDFT.casida_hermitianReduction`
states that, for `ω ≠ 0`, the Casida eigenproblem is equivalent to the
Hermitian eigenproblem

`S (A + B) S Z = ω² Z`

for the transformed amplitude `Z = S⁻¹ (X + Y)`, together with the
reconstruction `X - Y = ω⁻¹ (A + B) (X + Y)`, and that the reduced matrix
`S (A + B) S` is positive definite (hence Hermitian).  The squared excitation
energies are therefore positive real numbers, and all eigenvalues of the
reduced matrix are positive.  The Tamm–Dancoff approximation `B = 0` is the
smaller Hermitian problem `A X = ω X` with `Y = 0`.

The Theory Card displays `Z = (A - B)^{1/2} (X + Y)`.  The cited source
(Eq. (25) of the review) instead uses the inverse square root.  The artifact
formalizes the source-correct inverse square root in the main theorem and
proves the literal card formula separately under the extra hypothesis that
`A` and `B` commute (`TDDFT.casida_literalReduction_of_commute`); the
discrepancy is recorded in `report.json`.

Main declarations:

* `TDDFT.casida_hermitianReduction`: the Casida/Hermitian equivalence and
  positive definiteness of the reduced matrix.
* `TDDFT.reducedMatrix_posDef`, `TDDFT.reducedMatrix_eigenvalues_pos`:
  positivity of the reduced matrix and of all its eigenvalues.
* `TDDFT.casidaEigen_sq_pos`: positivity of `ω²` for a nonzero excitation
  amplitude.
* `TDDFT.casidaEigen_zeroB_iff`, `TDDFT.tda_hermitian_pos`: the
  Tamm–Dancoff limit and positivity of its excitation energies.
* `TDDFT.casidaMatrix_isHermitian_iff`,
  `TDDFT.casidaMatrix_not_isHermitian_of_B_ne_zero`: the Casida matrix is
  non-Hermitian when `B ≠ 0`.
* `TDDFT.casida_literalReduction_of_commute`: the literal card transformation
  under the additional commutativity hypothesis.
* `TDDFT.stable_casida_eigenpair` and `TDDFT.unstable_no_real_eigenpair`:
  concrete stable and unstable witnesses.

The artifact is restricted to the adiabatic single-excitation real-matrix
model.  Frequency-dependent kernels, double excitations, and the derivation of
`A` and `B` from a ground-state functional are outside its scope.
-/
