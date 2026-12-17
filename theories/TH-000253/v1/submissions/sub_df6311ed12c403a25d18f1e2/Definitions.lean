/-
Definitions for TH-000253: Nonadiabatic Crossing and Funnel Dynamics.

The card specifies a population-level Markov model in which attempt times form a
homogeneous Poisson process of rate `ν > 0`, each attempt has an independent
Landau–Zener reference-diabatic probability `P_dia = exp(-γ)`, and the selected
funnel-passage probability per attempt is `p = 1 - exp(-γ)`.  This file defines
the Landau–Zener exponent `γ`, the per-attempt probabilities, the discrete
survival and cumulative-passage probabilities, the geometric attempt-count mass
whose mean is the mean number of attempts, the effective funnel hazard
`k_f = ν p`, the continuous-time survival function, and the mean first-passage
time.

The kernel is reused through `ChemLean.Kernel.SIUnit` for units and
`ChemLean.Kernel.QuantityConvention` for symbol/unit/reference records.  No
coherent dynamics, memory, non-Poisson attempt times or outcome correlations
are represented.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace AIEDYN

open Real

noncomputable section

/-! ## Units and convention records -/

/-- The dimensionless unit `1`, used for probabilities and the LZ exponent. -/
def dimensionlessUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless :=
  ⟨"1", 1, by norm_num⟩

/-- The inverse-second unit `s^-1`, reused from the kernel hertz record. -/
def inverseSecondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

/-- Convention record for the Poisson attempt rate `ν`. -/
def attemptRateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ν"
    unit := "s^-1"
    reference := "homogeneous Poisson attempt process; time measured in s" }

/-- Convention record for the dimensionless Landau–Zener exponent `γ`. -/
def exponentConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ"
    unit := "1"
    reference := "linear two-state Landau–Zener exponent γ = 2π V^2 / (ħ |α|)" }

/-- Convention record for the per-attempt passage probability `p`. -/
def passageProbConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "p"
    unit := "1"
    reference := "selected funnel-passage probability per independent attempt" }

/-- Convention record for the discrete survival probability `S_n`. -/
def survivalAfterConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "S_n"
    unit := "1"
    reference := "no-passage probability after n independent attempts; S_0 = 1" }

/-- Convention record for the effective funnel hazard `k_f`. -/
def hazardConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k_f"
    unit := "s^-1"
    reference := "effective first-passage hazard from Poisson thinning, k_f = ν p" }

/-- Convention record for the continuous-time survival function `S(t)`. -/
def survivalTimeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "S(t)"
    unit := "1"
    reference := "population-level survival probability; S(0) = 1, time in s" }

/-- Convention record for the mean first-passage time `τ_f`. -/
def meanTimeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "τ_f"
    unit := "s"
    reference := "mean first-passage time of the effective exponential survival law" }

/-! ## Landau–Zener and funnel definitions -/

/-- The linear two-state Landau–Zener exponent
`γ = 2π V² / (ħ |α|)`, where `V` is the electronic coupling, `ħ` the reduced
Planck constant and `α = d(E₁ - E₂)/dt` the sweep rate at the crossing. -/
def gammaOf (V hbar alpha : ℝ) : ℝ :=
  2 * Real.pi * V ^ 2 / (hbar * |alpha|)

/-- The reference-diabatic probability per attempt, `P_dia = exp(-γ)`. -/
def pdia (gamma : ℝ) : ℝ :=
  Real.exp (-gamma)

/-- The selected funnel-passage probability per attempt, `p = 1 - P_dia`. -/
def passageProb (gamma : ℝ) : ℝ :=
  1 - pdia gamma

/-- The no-passage survival probability after `n` independent attempts,
`S_n = P_dia^n`. -/
def survivalAfter (gamma : ℝ) (n : ℕ) : ℝ :=
  (pdia gamma) ^ n

/-- The cumulative passage probability after `n` attempts, `1 - S_n`. -/
def cumulativePassage (gamma : ℝ) (n : ℕ) : ℝ :=
  1 - survivalAfter gamma n

/-- Probability mass that the first selected passage occurs on attempt `n + 1`
(that is, after exactly `n` failed attempts): `P_dia^n p`. -/
def firstPassageMass (gamma : ℝ) (n : ℕ) : ℝ :=
  survivalAfter gamma n * passageProb gamma

/-- Mean number of attempts to first passage, counting the successful attempt:
`∑_{n ≥ 0} (n + 1) P_dia^n p`. -/
def meanAttempts (gamma : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * firstPassageMass gamma n

/-- The effective funnel hazard from Poisson thinning, `k_f = ν p`. -/
def funnelHazard (nu gamma : ℝ) : ℝ :=
  nu * passageProb gamma

/-- The continuous-time survival function `S(t) = exp(-k_f t)`. -/
def survivalTime (nu gamma t : ℝ) : ℝ :=
  Real.exp (-(funnelHazard nu gamma) * t)

/-- The mean first-passage time of the effective exponential law,
`τ_f = 1 / k_f`. -/
def meanFirstPassageTime (nu gamma : ℝ) : ℝ :=
  (funnelHazard nu gamma)⁻¹

/-- The Poisson probability mass for `n` attempts during time `t` at rate `ν`:
`exp(-ν t) (ν t)^n / n!`. -/
def poissonAttemptWeight (nu t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(nu * t)) * (nu * t) ^ n / (n.factorial : ℝ)

/-- The no-passage probability obtained by Poisson thinning: average `S_n`
against the Poisson law of the number of attempts by time `t`. -/
def poissonNoPassage (nu gamma t : ℝ) : ℝ :=
  ∑' n : ℕ, poissonAttemptWeight nu t n * survivalAfter gamma n

end

end AIEDYN
