import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# Adiabatic-connection correlation energy: definitions

This module provides the local interface for the density-fixed adiabatic
connection of `TH-000227`.  The shared kernel supplies the quantity-convention
record; the path, its energy integrals, and the endpoint combinations are local
definitions recorded in `manifest.json`.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open ChemLean.Kernel
open scoped Interval

noncomputable section

/-- A density-fixed adiabatic-connection path `λ ↦ Ψ_λ`, `0 ≤ λ ≤ 1`.

`groundState λ` is an admissible minimizer of the model energy functional
`kinetic + λ * electron-electron repulsion + externalPotential lam` over all
admissible states, and every `groundState λ` on the path has the same density
`referenceDensity`.  `hartreeEnergy` is the fixed classical Hartree repulsion
`U[ρ]` for that density.  `integrability_W` records integrability of the
adiabatic-connection integrand on `[0, 1]`. -/
structure AdiabaticConnectionPath where
  State : Type
  Density : Type
  densityOf : State → Density
  admissible : State → Prop
  kineticExpectation : State → ℝ
  eeInteractionExpectation : State → ℝ
  externalPotential : ℝ → State → ℝ
  referenceDensity : Density
  groundState : ℝ → State
  groundState_admissible :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, admissible (groundState lam)
  density_fixed :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, densityOf (groundState lam) = referenceDensity
  groundState_minimizes :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ψ, admissible ψ →
      kineticExpectation (groundState lam) +
          lam * eeInteractionExpectation (groundState lam) +
          externalPotential lam (groundState lam) ≤
        kineticExpectation ψ + lam * eeInteractionExpectation ψ + externalPotential lam ψ
  hartreeEnergy : ℝ
  integrability_W :
    IntervalIntegrable
      (fun lam : ℝ => eeInteractionExpectation (groundState lam) - hartreeEnergy)
      volume 0 1
  convention : QuantityConvention := {
    symbol := "W_λ, E_xc, E_x, E_c"
    unit := "coherent-SI or Hartree"
    reference := "density-fixed path from lam = 0 Kohn–Sham to lam = 1 fully interacting"
  }

/-- Model energy expectation along a path at coupling strength `λ`. -/
def energyAt (P : AdiabaticConnectionPath) (lam : ℝ) (ψ : P.State) : ℝ :=
  P.kineticExpectation ψ + lam * P.eeInteractionExpectation ψ +
    P.externalPotential lam ψ

/-- Electron–electron repulsion expectation `⟨Ψ_λ | V_ee | Ψ_λ⟩` at coupling `λ`. -/
def couplingEE (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  P.eeInteractionExpectation (P.groundState lam)

/-- The adiabatic-connection exchange–correlation integrand
`W_lam = ⟨Ψ_λ | V_ee | Ψ_λ⟩ - U[ρ]`. -/
def W (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  couplingEE P lam - P.hartreeEnergy

/-- Exact exchange–correlation energy `E_xc = ∫₀¹ W_λ dλ`. -/
def xcEnergy (P : AdiabaticConnectionPath) : ℝ :=
  ∫ lam in (0 : ℝ)..1, W P lam

/-- Exact exchange energy `E_x = W_0`. -/
def exactExchange (P : AdiabaticConnectionPath) : ℝ :=
  W P 0

/-- Correlation energy `E_c = E_xc - E_x`. -/
def correlationEnergy (P : AdiabaticConnectionPath) : ℝ :=
  xcEnergy P - exactExchange P

/-- Integrand of the correlation-only integral,
`⟨Ψ_λ | V_ee | Ψ_λ⟩ - ⟨Ψ_0 | V_ee | Ψ_0⟩`. -/
def correlationIntegrand (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  couplingEE P lam - couplingEE P 0

/-- The noninteracting Kohn–Sham endpoint `Ψ_0`. -/
def ksState (P : AdiabaticConnectionPath) : P.State :=
  P.groundState 0

/-- The fully interacting endpoint `Ψ_1`. -/
def fullyInteractingState (P : AdiabaticConnectionPath) : P.State :=
  P.groundState 1

end

end ChemLean.ACHYB