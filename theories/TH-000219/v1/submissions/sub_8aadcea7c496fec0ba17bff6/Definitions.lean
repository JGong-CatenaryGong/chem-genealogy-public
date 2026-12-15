import ChemLean.Kernel.Units
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Definitions for the linear-response TDDFT Casida equation

This file introduces the real Casida block matrix, the Casida eigenproblem,
the block (excitation/de-excitation) formulation, the positive-definite square
root of `A - B`, and the Hermitian reduced matrix
`(A - B)^{1/2} (A + B) (A - B)^{1/2}`.

The square root is the canonical positive square root supplied by Mathlib's
continuous functional calculus for matrices (`CFC.sqrt`), with the matrix
order opened locally.  The definitions themselves impose no positivity
assumptions; those appear as explicit hypotheses on the theorems.
-/

open scoped MatrixOrder
open Matrix

namespace TDDFT

noncomputable section

/-- Square real matrices of size `N`, representing the orbital-Hessian blocks
`A` and `B` in a finite single-excitation manifold. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- Unit and reference-state convention for the Casida matrices and excitation
energies.  This reuses the shared `ChemLean.Kernel.QuantityConvention` record. -/
def casidaConvention : ChemLean.Kernel.QuantityConvention := {
  symbol := "A, B, ω"
  unit := "hartree"
  reference := "adiabatic linear-response orbital Hessians at a stable reference state; positive ω is an excitation energy"
}

/-- The real Casida matrix `[[A, B], [-B, -A]]` on the doubled space
`Fin N ⊕ Fin N`.  Its first block collects excitation amplitudes and its
second block de-excitation amplitudes. -/
def casidaMatrix {N : ℕ} (A B : Mat N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks A B (-B) (-A)

/-- The amplitude vector `(X, Y)` assembled as a vector on `Fin N ⊕ Fin N`. -/
def casidaVector {N : ℕ} (X Y : Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim X Y

/-- The Casida eigenproblem
`[[A, B], [-B, -A]] (X, Y) = ω (X, Y)` for real matrices `A`, `B`, real
vectors `X`, `Y`, and a real frequency `ω`. -/
def casidaEigen {N : ℕ} (A B : Mat N) (X Y : Fin N → ℝ) (ω : ℝ) : Prop :=
  casidaMatrix A B *ᵥ casidaVector X Y = ω • casidaVector X Y

/-- The equivalent block equations obtained by writing
`U = X + Y` and `V = X - Y`:
`(A + B) U = ω V` and `(A - B) V = ω U`. -/
def casidaBlockEigen {N : ℕ} (A B : Mat N) (U V : Fin N → ℝ) (ω : ℝ) : Prop :=
  (A + B) *ᵥ U = ω • V ∧ (A - B) *ᵥ V = ω • U

/-- The excitation-plus-de-excitation amplitude `U = X + Y`. -/
def amplitudeSum {N : ℕ} (X Y : Fin N → ℝ) : Fin N → ℝ :=
  X + Y

/-- The excitation-minus-de-excitation amplitude `V = X - Y`. -/
def amplitudeDiff {N : ℕ} (X Y : Fin N → ℝ) : Fin N → ℝ :=
  X - Y

/-- The canonical positive-definite square root of a real matrix, defined via
the continuous functional calculus.  Properties such as `S * S = M` are proved
under the explicit hypothesis `M.PosDef`. -/
noncomputable def sqrtMat {N : ℕ} (M : Mat N) : Mat N :=
  CFC.sqrt M

/-- The Hermitian reduced matrix
`H = (A - B)^{1/2} (A + B) (A - B)^{1/2}`. -/
noncomputable def reducedMatrix {N : ℕ} (A B : Mat N) : Mat N :=
  sqrtMat (A - B) * (A + B) * sqrtMat (A - B)

/-- The reduced eigenproblem `H Z = ω² Z`. -/
def reducedEigen {N : ℕ} (A B : Mat N) (Z : Fin N → ℝ) (ω : ℝ) : Prop :=
  reducedMatrix A B *ᵥ Z = (ω ^ 2) • Z

/-- The reduction map `Z = (A - B)^{-1/2} (X + Y)`, i.e. the inverse of the
positive square root of `A - B` applied to the sum of the excitation and
de-excitation amplitudes. -/
noncomputable def hermitianReductionMap {N : ℕ} (A B : Mat N) (X Y : Fin N → ℝ) :
    Fin N → ℝ :=
  (sqrtMat (A - B))⁻¹ *ᵥ (X + Y)

end

end TDDFT
