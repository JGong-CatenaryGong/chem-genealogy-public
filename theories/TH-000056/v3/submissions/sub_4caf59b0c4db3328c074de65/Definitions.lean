/-
Roothaan–Hall self-consistent-field equations.

This file fixes the vocabulary of the finite-basis (LCAO) matrix formulation of the
closed-shell Hartree–Fock equations: two-electron repulsion integrals, the core
Hamiltonian, the overlap matrix, the closed-shell density matrix built from the
occupied orbital coefficients, the Coulomb-minus-exchange contraction `G(P)`, the
Fock matrix `F(P) = H_core + G(P)`, the Roothaan–Hall equations in elementwise and
matrix form, the SCF energy functional and the self-consistency predicate.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import ChemLean.Kernel.Spectral

open Matrix
open scoped BigOperators

namespace ChemLean.Theory.RoothaanHall

/-! ## Basis-set data -/

/-- Two-electron repulsion integrals `(μν|λσ)` over the atomic-orbital basis,
in Hartree atomic units. -/
abbrev ERI (ι : Type*) := ι → ι → ι → ι → ℝ

/-- Core Hamiltonian matrix `H^core = T + V_ne` in the AO basis. -/
abbrev CoreHamiltonian (ι : Type*) := Matrix ι ι ℝ

/-- Overlap matrix `S` of the (non-orthogonal) AO basis. -/
abbrev OverlapMatrix (ι : Type*) := Matrix ι ι ℝ

/-! ## Density, Fock matrix, Roothaan–Hall equations -/

/-- Closed-shell density matrix `P = 2 ∑_{i ∈ occ} c_i c_iᵀ`, i.e. `P_{λσ} = 2 ∑_i C_{λi} C_{σi}`.
The index type `κ` enumerates the occupied molecular orbitals; each spatial orbital hosts
two electrons, whence the factor `2`. -/
noncomputable def densityMatrix {ι κ : Type*} [Fintype κ]
    (C : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (C * Cᵀ)

/-- Coulomb part of the two-electron contraction: `∑_{λσ} P_{λσ} (μν|λσ)`. -/
noncomputable def coulombPart {ι : Type*} [Fintype ι]
    (eri : ERI ι) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun μ ν => ∑ l, ∑ s, P l s * eri μ ν l s

/-- Exchange part of the two-electron contraction: `∑_{λσ} P_{λσ} (μλ|νσ)`. -/
noncomputable def exchangePart {ι : Type*} [Fintype ι]
    (eri : ERI ι) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun μ ν => ∑ l, ∑ s, P l s * eri μ l ν s

/-- Coulomb-minus-exchange contraction `G(P)` of the density matrix:
`G(P)_{μν} = ∑_{λσ} P_{λσ} [(μν|λσ) - 1/2 (μλ|νσ)]`. -/
noncomputable def coulombExchange {ι : Type*} [Fintype ι]
    (eri : ERI ι) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun μ ν => ∑ l, ∑ s, P l s * (eri μ ν l s - (1 / 2) * eri μ l ν s)

/-- Fock matrix `F(P) = H^core + G(P)`. -/
noncomputable def fockMatrix {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  H + coulombExchange eri P

/-- Roothaan–Hall equations in the elementwise form of the theory card:
`∑_ν F_{μν} c_{νi} = ε_i ∑_ν S_{μν} c_{νi}` for every basis function `μ` and orbital `i`. -/
def RoothaanHallEquations {ι κ : Type*} [Fintype ι]
    (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) : Prop :=
  ∀ μ i, ∑ ν, F μ ν * C ν i = ε i * ∑ ν, S μ ν * C ν i

/-- Roothaan–Hall equations in matrix form `FC = SCE`, with `E = diagonal ε`. -/
def RoothaanHallMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) : Prop :=
  F * C = S * C * diagonal ε

/-- The occupied orbital block is orthonormal in the `S` metric: `Cᵀ S C = 1`. -/
def SOrthonormal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Prop :=
  Cᵀ * S * C = 1

/-! ## Energy and self-consistency -/

/-- Entrywise (Frobenius) inner product of real square matrices,
`⟨A, B⟩ = ∑_{μν} A_{μν} B_{μν}`. -/
noncomputable def traceProduct {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ μ, ∑ ν, A μ ν * B μ ν

/-- Closed-shell SCF energy `E = 1/2 Tr[P (H + F)]`. -/
noncomputable def closedShellEnergy {ι : Type*} [Fintype ι]
    (P H F : Matrix ι ι ℝ) : ℝ :=
  (1 / 2) * traceProduct P (H + F)

/-- A self-consistent LCAO solution: `(C, ε)` solves the Roothaan–Hall equations with the
Fock matrix rebuilt from the density of `C` itself, and `C` is `S`-orthonormal. -/
def IsSelfConsistent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (S : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (ε : κ → ℝ) : Prop :=
  RoothaanHallEquations S (fockMatrix H eri (densityMatrix C)) C ε ∧ SOrthonormal S C

/-- The Fock matrix built from the density of a coefficient block: the SCF map
`C ↦ F(P(C))` that is iterated to self-consistency. -/
noncomputable def scfFockMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι ι ℝ) (eri : ERI ι) (C : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  fockMatrix H eri (densityMatrix C)

end ChemLean.Theory.RoothaanHall
