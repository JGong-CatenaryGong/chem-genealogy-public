import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Hohenberg–Kohn external-potential uniqueness: definitions

A finite-grid model of ground-state density-functional theory.  A state is an
amplitude `φ : X → ℝ` on a finite set `X` of grid points; the electron density is
`ρ(x) = φ(x)^2`; the energy functional is the internal (kinetic plus
electron–electron) part `F φ` plus the external-potential term `∑ₓ v(x) ρ(x)`.
-/

namespace HK

open scoped BigOperators

variable {X : Type*} [Fintype X]

/-- Single-particle amplitude on the grid. -/
def Amplitude (X : Type*) := X → ℝ

/-- External one-electron potential on the grid. -/
def Potential (X : Type*) := X → ℝ

/-- Electron density induced by an amplitude: `ρ(x) = φ(x)^2`. -/
def density (φ : Amplitude X) : X → ℝ := fun x => φ x ^ 2

/-- Total energy functional: internal part plus the external-potential term. -/
def energy (F : Amplitude X → ℝ) (v : Potential X) (φ : Amplitude X) : ℝ :=
  F φ + ∑ x, v x * density φ x

/-- `φ` is a ground state of the Hamiltonian with external potential `v`. -/
def IsGround (F : Amplitude X → ℝ) (v : Potential X) (φ : Amplitude X) : Prop :=
  ∀ ψ, energy F v φ ≤ energy F v ψ

/-- Nondegeneracy hypothesis: each potential has at most one ground state. -/
def UniqueGround (F : Amplitude X → ℝ) : Prop :=
  ∀ (v : Potential X) (φ ψ : Amplitude X), IsGround F v φ → IsGround F v ψ → φ = ψ

/-- `φ` solves the eigenvalue problem of the Hamiltonian whose internal operator is `G`. -/
def EigenPair (G : Amplitude X → X → ℝ) (v : Potential X) (E : ℝ) (φ : Amplitude X) : Prop :=
  ∀ x, G φ x + v x * φ x = E * φ x

/-- Two potentials differ by an additive constant. -/
def DifferByConstant (va vb : Potential X) : Prop :=
  ∃ c : ℝ, ∀ x, va x - vb x = c

end HK
