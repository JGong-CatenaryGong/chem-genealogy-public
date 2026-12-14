import ChemLean.Kernel.Units
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Density matrices and von Neumann entropy: definitions (TH-000195)

Finite-dimensional model on the complex Hilbert space `Fin d → ℂ` with its
standard orthonormal basis.  A density operator is a positive semidefinite,
self-adjoint complex matrix of trace one.  Observables are matrices with
expectation `Tr(ρ A)`.  The von Neumann entropy is defined from the spectral
eigenvalues of the Hermitian density matrix, using `Real.negMulLog x = -x log x`
(which equals `0` at `x = 0`).  The Boltzmann constant is taken from the
shared kernel structure `ChemLean.Kernel.PhysicalConstants`.

Matrix exponential `NormedSpace.exp` is used for the unitary evolution
operator `U(t) = exp(-i t H / ℏ)`.
-/

open scoped Matrix ComplexOrder

namespace DMVN

/-- Complex square matrices on the `d`-dimensional Hilbert space `Fin d → ℂ`. -/
abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Complex state vectors in the `d`-dimensional Hilbert space `ℂ^d`. -/
abbrev CVector (d : ℕ) := Fin d → ℂ

noncomputable section

/-- A finite-dimensional density operator: a positive semidefinite,
    self-adjoint complex matrix with trace one. -/
structure DensityOperator (d : ℕ) where
  matrix : CMatrix d
  isHermitian : matrix.IsHermitian
  posSemidef : matrix.PosSemidef
  trace_eq_one : matrix.trace = 1

/-- Expectation value of an observable `A` in state `ρ`: `⟨A⟩ = Tr(ρ A)`. -/
def expectation {d : ℕ} (ρ : DensityOperator d) (A : CMatrix d) : ℂ :=
  (ρ.matrix * A).trace

/-- The standard Hermitian inner product `⟨ψ, φ⟩ = ∑ i, conj(ψ i) * φ i`
    on `ℂ^d` (linear in the second argument). -/
def inner {d : ℕ} (ψ φ : CVector d) : ℂ :=
  ∑ i, star (ψ i) * φ i

/-- A vector is normalized when `⟨ψ, ψ⟩ = 1`. -/
def IsNormalized {d : ℕ} (ψ : CVector d) : Prop :=
  inner ψ ψ = 1

/-- Rank-one density matrix `|ψ⟩⟨ψ|` with entries `ψ i * conj(ψ j)`. -/
def pureStateMatrix {d : ℕ} (ψ : CVector d) : CMatrix d :=
  Matrix.vecMulVec ψ (star ψ)

/-- A density operator is pure when it is an idempotent projector: `ρ^2 = ρ`. -/
def IsPure {d : ℕ} (ρ : DensityOperator d) : Prop :=
  ρ.matrix * ρ.matrix = ρ.matrix

/-- A density operator is mixed when it is not pure. -/
def IsMixed {d : ℕ} (ρ : DensityOperator d) : Prop :=
  ¬ IsPure ρ

/-- Purity as the real part of `Tr(ρ^2)`. -/
def purity {d : ℕ} (ρ : DensityOperator d) : ℝ :=
  ((ρ.matrix * ρ.matrix).trace).re

/-- Canonical spectral eigenvalues of a density operator (the eigenvalues of
    its underlying Hermitian matrix). -/
noncomputable def eigenvalues {d : ℕ} (ρ : DensityOperator d) : Fin d → ℝ :=
  ρ.isHermitian.eigenvalues

/-- Canonical unitary of eigenvectors diagonalizing a density operator. -/
noncomputable def eigenvectorUnitary {d : ℕ} (ρ : DensityOperator d) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ρ.isHermitian.eigenvectorUnitary

/-- Von Neumann entropy in nats times the Boltzmann constant:
    `S(ρ) = -k_B ∑ λ_i log λ_i = k_B ∑ Real.negMulLog λ_i`,
    with `0 log 0 = 0`. -/
def vonNeumannEntropy (C : ChemLean.Kernel.PhysicalConstants) {d : ℕ}
    (ρ : DensityOperator d) : ℝ :=
  C.kB * ∑ i, Real.negMulLog (eigenvalues ρ i)

/-- Matrix logarithm `log A` defined by continuous functional calculus of a
    Hermitian matrix, with value `0` at zero eigenvalue. -/
def matrixLog {d : ℕ} (A : CMatrix d) (hA : A.IsHermitian) : CMatrix d :=
  hA.cfc (fun x => if x = 0 then 0 else Real.log x)

/-- The logarithm of a density operator's matrix. -/
def logDensity {d : ℕ} (ρ : DensityOperator d) : CMatrix d :=
  matrixLog ρ.matrix ρ.isHermitian

/-- A time-independent finite-dimensional Hamiltonian, represented by a
    Hermitian matrix. -/
structure Hamiltonian (d : ℕ) where
  matrix : CMatrix d
  isHermitian : matrix.IsHermitian

/-- Skew-Hermitian generator `-i t H / ℏ` of the unitary evolution group. -/
def evolutionGenerator {d : ℕ} (H : Hamiltonian d) (hbar t : ℝ) : CMatrix d :=
  (Complex.I * ((-(t / hbar) : ℝ) : ℂ)) • H.matrix

/-- Unitary evolution operator `U(t) = exp(-i t H / ℏ)`. -/
def evolutionOperator {d : ℕ} (H : Hamiltonian d) (hbar t : ℝ) : CMatrix d :=
  NormedSpace.exp (evolutionGenerator H hbar t)

/-- Unitary conjugation `ρ ↦ U ρ U†` of a density operator. -/
def unitaryConjugate {d : ℕ} (U : CMatrix d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : DensityOperator d) :
    DensityOperator d where
  matrix := U * ρ.matrix * star U
  isHermitian := by
    have hUstar : star U * U = 1 := hU.1
    have hρstar : star ρ.matrix = ρ.matrix := ρ.isHermitian.star_eq
    change star (U * ρ.matrix * star U) = U * ρ.matrix * star U
    rw [star_mul, star_mul, star_star, hρstar]
    -- star (U * ρ * star U) = U * ρ * star U
    simp only [mul_assoc]
  posSemidef := by
    have hUnit : IsUnit U := by
      refine isUnit_iff_exists_inv.mpr ⟨star U, ?_⟩
      exact hU.2
    rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hUnit]
    exact ρ.posSemidef
  trace_eq_one := by
    have hUstar : star U * U = 1 := hU.1
    have ht : (U * ρ.matrix * star U).trace = ρ.matrix.trace := by
      rw [Matrix.trace_mul_cycle]
      -- trace (star U * U * ρ) = trace ρ
      have : star U * U = 1 := hUstar
      rw [this, one_mul]
    rw [ht, ρ.trace_eq_one]

/-- Real part of the observable expectation `Tr(ρ A)`. -/
def expectationReal {d : ℕ} (ρ : DensityOperator d) (A : CMatrix d) : ℝ :=
  (expectation ρ A).re

end

end DMVN
