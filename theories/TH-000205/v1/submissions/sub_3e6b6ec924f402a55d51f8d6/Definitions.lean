import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Definitions for the linearized Poisson–Boltzmann equation (TH-000205)

This module fixes the mean-field electrolyte data, the nonlinear Poisson–Boltzmann
charge source, its first-order linearization about zero potential, the screening
constant `κ`, the Debye length `λ_D = κ⁻¹`, and the planar and radial screened
potentials.

All fields are represented as real scalars in a coherent SI unit system:
potential `ψ` in volts, permittivity `ε` in F/m, bulk number densities `n_i∞` in
m⁻³, signed charge numbers `z_i` dimensionless, temperature `T` in kelvin, and
the elementary charge and Boltzmann constant taken from
`ChemLean.Kernel.PhysicalConstants`.
-/

noncomputable section
open scoped BigOperators
open Filter

namespace LPB

/-- Mean-field electrolyte data with finite species index `ι`:
constant positive solvent permittivity `ε`, positive temperature `T`, positive
bulk number densities `n_i∞`, signed charge numbers `z_i : ℤ`, and explicit bulk
electroneutrality `∑ i, z_i n_i∞ = 0`. -/
structure Electrolyte (ι : Type*) [Fintype ι] where
  constants : ChemLean.Kernel.PhysicalConstants
  ε : ℝ
  ε_pos : 0 < ε
  T : ℝ
  T_pos : 0 < T
  n : ι → ℝ
  n_pos : ∀ i, 0 < n i
  z : ι → ℤ
  electroneutral : ∑ i, (z i : ℝ) * n i = 0
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "ψ, ε, n_i∞, z_i, T"
    unit := "V, F m^-1, m^-3, 1, K"
    reference := "coherent SI; bulk potential reference ψ → 0 at infinity"
  }

variable {ι : Type*} [Fintype ι]

/-- Boltzmann exponent `-z_i e ψ / (k_B T)` for ion `i` at potential `ψ`. -/
def boltzmannExponent (E : Electrolyte ι) (i : ι) (ψ : ℝ) : ℝ :=
  - (((E.z i : ℝ) * E.constants.eCharge * ψ) / (E.constants.kB * E.T))

/-- Boltzmann occupation factor `exp(-z_i e ψ / (k_B T))`. -/
def boltzmannOccupancy (E : Electrolyte ι) (i : ι) (ψ : ℝ) : ℝ :=
  Real.exp (boltzmannExponent E i ψ)

/-- Nonlinear ionic charge density `ρ(ψ) = ∑_i z_i e n_i∞ exp(-z_i e ψ / (k_B T))`
in C/m³. -/
def nonlinearChargeDensity (E : Electrolyte ι) (ψ : ℝ) : ℝ :=
  ∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i * boltzmannOccupancy E i ψ

/-- Nonlinear Poisson–Boltzmann source `-ε⁻¹ ρ(ψ)`. -/
def nonlinearSource (E : Electrolyte ι) (ψ : ℝ) : ℝ :=
  -(E.ε)⁻¹ * nonlinearChargeDensity E ψ

/-- First-order (weak-potential) expansion of the ionic charge density:
`∑_i z_i e n_i∞ (1 - z_i e ψ / (k_B T))`. -/
def linearizedChargeDensity (E : Electrolyte ι) (ψ : ℝ) : ℝ :=
  ∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
    (1 - (E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T))

/-- Linearized Poisson–Boltzmann source `-ε⁻¹` times the first-order charge density. -/
def linearizedSource (E : Electrolyte ι) (ψ : ℝ) : ℝ :=
  -(E.ε)⁻¹ * linearizedChargeDensity E ψ

/-- Remainder of the first-order expansion of the Boltzmann factor,
`nonlinearSource E ψ - linearizedSource E ψ`, written as the exponential Taylor
remainder sum. -/
def linearizationRemainder (E : Electrolyte ι) (ψ : ℝ) : ℝ :=
  -(E.ε)⁻¹ * ∑ i, (E.z i : ℝ) * E.constants.eCharge * E.n i *
    (boltzmannOccupancy E i ψ -
      (1 - (E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T)))

/-- Squared inverse Debye shielding length (screening constant)
`κ² = e² (ε k_B T)⁻¹ ∑_i n_i∞ z_i²` in m⁻². -/
def kappaSq (E : Electrolyte ι) : ℝ :=
  (E.constants.eCharge) ^ 2 / (E.ε * E.constants.kB * E.T) *
    ∑ i, E.n i * (E.z i : ℝ) ^ 2

/-- Inverse Debye length `κ = √(κ²)`, in m⁻¹. -/
def kappa (E : Electrolyte ι) : ℝ := Real.sqrt (kappaSq E)

/-- Debye length `λ_D = κ⁻¹`, in metres. -/
def debyeLength (E : Electrolyte ι) : ℝ := (kappa E)⁻¹

/-- Ordinary second derivative `ψ''`. -/
def secondDeriv (ψ : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv ψ) x

/-- Radial Laplacian of a radial function on `ℝ`,
`ψ''(r) + (2/r) ψ'(r)` (used for `r ≠ 0`). -/
def radialLaplacian (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv ψ) r + (2 / r) * deriv ψ r

/-- Planar (one-dimensional) nonlinear Poisson–Boltzmann equation. -/
def SatisfiesNonlinearPBE1D (E : Electrolyte ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ x, secondDeriv ψ x = nonlinearSource E (ψ x)

/-- Planar linearized Poisson–Boltzmann (Helmholtz) equation `ψ'' = κ² ψ`. -/
def SatisfiesLinearizedPBE1D (E : Electrolyte ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ x, secondDeriv ψ x = kappaSq E * ψ x

/-- Radial nonlinear Poisson–Boltzmann equation `ψ'' + (2/r) ψ' = -ε⁻¹ ρ(ψ)` off the origin. -/
def SatisfiesNonlinearPBERadial (E : Electrolyte ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ r, r ≠ 0 → radialLaplacian ψ r = nonlinearSource E (ψ r)

/-- Radial linearized Poisson–Boltzmann (Helmholtz) equation off the origin. -/
def SatisfiesLinearizedPBERadial (E : Electrolyte ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ r, r ≠ 0 → radialLaplacian ψ r = kappaSq E * ψ r

/-- Planar weak-potential solution with surface value `ψ0`:
`ψ(x) = ψ0 exp(-κ x)`. -/
def planarPotential (E : Electrolyte ι) (ψ0 : ℝ) (x : ℝ) : ℝ :=
  ψ0 * Real.exp (-(kappa E) * x)

/-- Screened Coulomb (Yukawa) radial potential for a central charge `q`, permittivity
`ε`, screening parameter `κ`, and radius `r`:
`ψ(r) = q exp(-κ r) / (4π ε r)`, written as
`(q / (4π ε)) * (exp(-κ r) / r)` with Lean's total division. -/
def screenedCoulomb (ε q κ r : ℝ) : ℝ :=
  (q / (4 * Real.pi * ε)) * (Real.exp (-(κ) * r) / r)

/-- Yukawa potential associated with an electrolyte and central point charge `q`. -/
def yukawaPotential (E : Electrolyte ι) (q : ℝ) (r : ℝ) : ℝ :=
  screenedCoulomb E.ε q (kappa E) r

/-- Coulomb potential `q / (4π ε r)`. -/
def coulombPotential (ε q r : ℝ) : ℝ :=
  (q / (4 * Real.pi * ε)) * r⁻¹

/-- Dimensionless weak-potential variables `z_i e ψ / (k_B T)` for all species. -/
def weakPotentialVariables (E : Electrolyte ι) (ψ : ℝ) : ι → ℝ :=
  fun i => (E.z i : ℝ) * E.constants.eCharge * ψ / (E.constants.kB * E.T)

end LPB
