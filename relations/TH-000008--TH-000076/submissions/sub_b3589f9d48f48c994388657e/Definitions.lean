import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Landau–Zener Hamiltonian versus Hellmann–Feynman derivatives: definitions

The left card (TH-000008) declares a two-level system with constant coupling `V`,
energy-difference slope `α ≠ 0` and `ℏ > 0`, whose asymptotic diabatic survival
probability is `P_dia = exp (-Ξ)`, `Ξ = 2 π V² / (ℏ |α|)`.

The right card (TH-000076) states the Hellmann–Feynman identity
`dE/dλ = ⟨ψ|∂Ĥ/∂λ|ψ⟩` for a normalized eigenpair depending on a parameter `λ`.

This file writes the *instantaneous* two-level Hamiltonian of the Landau–Zener
sweep as a function of the sweep parameter `λ = α t`, together with its explicit
eigenpairs, so that the Hellmann–Feynman identity can be checked on it and the
Landau–Zener exponent can be rewritten through the minimal adiabatic gap.
-/

namespace ChemRelation

open Matrix
open ChemLean.Kernel

/-- Instantaneous two-level Hamiltonian of the linear sweep, in the diabatic
basis, as a function of the parameter `λ = α t`:

`H(λ) = [[λ/2, V], [V, -λ/2]]`.

The diabatic energies are `±λ/2`, so the diabatic gap is exactly `λ`, and the
constant off-diagonal coupling is `V`. -/
noncomputable def lzH (lam V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam / 2, V; V, -lam / 2]

/-- The parameter derivative `∂H/∂λ` of the Landau–Zener Hamiltonian. It is the
constant matrix `diag(1/2, -1/2)`. -/
noncomputable def dH : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 0; 0, -1 / 2]

/-- Upper adiabatic energy `E₊(λ) = √(V² + λ²/4)`. -/
noncomputable def Eplus (lam V : ℝ) : ℝ :=
  Real.sqrt (V ^ 2 + lam ^ 2 / 4)

/-- Lower adiabatic energy `E₋(λ) = -√(λ²/4 + V²)`. -/
noncomputable def Eminus (lam V : ℝ) : ℝ :=
  -Eplus lam V

/-- Unnormalized eigenvector of `H(λ)` with eigenvalue `E₊(λ)`: `(V, E₊ - λ/2)`. -/
noncomputable def psiPlus (lam V : ℝ) : Fin 2 → ℝ :=
  ![V, Eplus lam V - lam / 2]

/-- Unnormalized eigenvector of `H(λ)` with eigenvalue `E₋(λ)`: `(V, E₋ - λ/2)`. -/
noncomputable def psiMinus (lam V : ℝ) : Fin 2 → ℝ :=
  ![V, Eminus lam V - lam / 2]

/-- Matrix element `⟨v| D |v⟩` written as a sum, for an unnormalized vector `v`. -/
noncomputable def expect (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℝ :=
  ∑ i, v i * (D *ᵥ v) i

/-- Squared norm `⟨v|v⟩` as a sum. -/
noncomputable def normSq (v : Fin 2 → ℝ) : ℝ :=
  ∑ i, v i * v i

/-- The normalized Hellmann–Feynman matrix element `⟨ψ|∂H/∂λ|ψ⟩ / ⟨ψ|ψ⟩`. -/
noncomputable def hfExpectation (lam V : ℝ) : ℝ :=
  expect dH (psiPlus lam V) / normSq (psiPlus lam V)

/-- Minimal adiabatic gap `Δ_min = 2|V|`, attained at the crossing `λ = 0`. -/
noncomputable def minimalGap (V : ℝ) : ℝ := 2 * |V|

/-- Adiabatic gap `Δ(λ) = E₊(λ) - E₋(λ) = 2√(λ²/4 + V²)`. -/
noncomputable def adiabaticGap (lam V : ℝ) : ℝ := Eplus lam V - Eminus lam V

/-- Landau–Zener exponent written through the minimal gap instead of the coupling:
`Ξ = π Δ_min² / (2 ℏ |α|)`. -/
noncomputable def exponentOfGap (DeltaMin hbar alpha : ℝ) : ℝ :=
  Real.pi * DeltaMin ^ 2 / (2 * hbar * |alpha|)

/-- Symbol/unit convention of the comparison. -/
def twoLevelConvention : QuantityConvention :=
  { symbol := "H(λ) = [[λ/2, V], [V, -λ/2]], λ = α t"
    unit := "J for energies, J⁻¹ for the parameter derivative, J·s for ℏ, J/s for α"
    reference := "diabatic basis of the two-level Landau–Zener model" }

end ChemRelation
