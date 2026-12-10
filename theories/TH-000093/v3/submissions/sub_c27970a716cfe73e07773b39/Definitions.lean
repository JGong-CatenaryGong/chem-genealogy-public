import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import ChemLean.Kernel.Spectral

/-!
# Lindblad master equation: definitions

Finite-dimensional Lindblad generator on complex matrices,
`LIND.lindblad H Ls ρ = -i[H,ρ] + ∑ k, (L ρ Lᴴ - ½{LᴴL,ρ})`,
together with the Hermiticity and unit-trace predicates for density matrices.
-/

noncomputable section

namespace LIND

open Matrix

/-- Square complex matrices of size `n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Commutator `[A,B] = AB - BA`. -/
def comm {n : ℕ} (A B : Mat n) : Mat n := A * B - B * A

/-- Hamiltonian part `-i[H,ρ]` of the Lindblad generator (units `ħ = 1`). -/
def hamTerm {n : ℕ} (H ρ : Mat n) : Mat n := (-Complex.I) • comm H ρ

/-- Single-operator dissipator `L ρ Lᴴ - ½(LᴴL ρ + ρ LᴴL)`. -/
def dissTerm {n : ℕ} (L ρ : Mat n) : Mat n :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

/-- Sum of dissipators over finitely many Lindblad operators. -/
def dissTermSum {n m : ℕ} (Ls : Fin m → Mat n) (ρ : Mat n) : Mat n :=
  ∑ k, dissTerm (Ls k) ρ

/-- The Lindblad generator. -/
def lindblad {n m : ℕ} (H : Mat n) (Ls : Fin m → Mat n) (ρ : Mat n) : Mat n :=
  hamTerm H ρ + dissTermSum Ls ρ

/-- Hermiticity of a matrix, `Mᴴ = M`. -/
def IsHermitianMat {n : ℕ} (M : Mat n) : Prop := Mᴴ = M

/-- Density matrix: Hermitian with unit trace.
Positivity is recorded as a hypothesis of the physical reading, not as a matrix predicate here. -/
def IsDensity {n : ℕ} (ρ : Mat n) : Prop := IsHermitianMat ρ ∧ ρ.trace = 1

end LIND
