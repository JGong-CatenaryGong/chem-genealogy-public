import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Units
import ChemLean.Kernel.Dimensions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for TH-000232: Photon-counting quantum yield of one prompt state

The local definitions describe a single homogeneous prompt emitting state with
population `N(t)`, initial population `N0`, radiative rate `kr` and total
nonradiative rate `knr`.  The total decay rate is `kr + knr`, the population
trajectory solves the first-order decay equation, the lifetime is the reciprocal
of the total decay rate, the photon count is the complete time integral of the
radiative flux, and the quantum yield is that count per initially excited state.
All quantities are real numbers; the shared kernel records `QuantityConvention`
and `SIUnit` metadata and exposes the population trajectory through
`ConcentrationTrajectory`.
-/

namespace PHOTONQY

noncomputable section

/-- Total decay rate `k = kr + knr` of the emitting state. -/
def totalRate (kr knr : ℝ) : ℝ := kr + knr

/-- Population trajectory `N(t) = N0 * exp(-(kr + knr) * t)`. -/
def population (N0 kr knr : ℝ) (t : ℝ) : ℝ :=
  N0 * Real.exp ((-(totalRate kr knr)) * t)

/-- Lifetime `τ = 1 / (kr + knr)`. -/
def lifetime (kr knr : ℝ) : ℝ := (totalRate kr knr)⁻¹

/-- Total radiative photon count `N_γ = ∫_0^∞ kr * N(t) dt`. -/
def photonCount (N0 kr knr : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), kr * population N0 kr knr t

/-- Quantum yield `Φ = N_γ / N_0` for the reference initial population `N0`. -/
def quantumYield (N0 kr knr : ℝ) : ℝ := photonCount N0 kr knr / N0

/-- Reconstructed radiative rate `kr = Φ / τ` from yield and lifetime. -/
def radiativeRateFromYield (Φ τ : ℝ) : ℝ := Φ / τ

/-- Reconstructed total nonradiative rate `knr = (1 - Φ) / τ`. -/
def nonradiativeRateFromYield (Φ τ : ℝ) : ℝ := (1 - Φ) / τ

/-- Unit and reference convention for the population trajectory. -/
def populationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "N(t)"
    unit := "count of excited states (dimensionless reference population)"
    reference := "single homogeneous prompt emitting state with N(0) = N0" }

/-- Unit and reference convention for the photon count. -/
def photonCountConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "N_γ"
    unit := "photon count, normalized by the same reference population as N0"
    reference := "ideal complete time integration over t ∈ [0, ∞) with no secondary excitation" }

/-- Unit and reference convention for the quantum yield. -/
def yieldConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "Φ"
    unit := "dimensionless"
    reference := "one initially excited state (N0 = 1) as the unit reference" }

/-- Kernel `SIUnit` record for the lifetime unit second. -/
def secondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.time :=
  ChemLean.Kernel.SIUnit.second

/-- Kernel `SIUnit` record for the rate-constant unit inverse second. -/
def inverseSecondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

/-- Kernel `SIUnit` record for a dimensionless count. -/
def countUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless :=
  { symbol := "1", toSI := 1, toSI_pos := by norm_num }

/-- The population trajectory exposed through the shared kernel interface
`ChemLean.Kernel.ConcentrationTrajectory`. -/
def populationTrajectory (N0 kr knr : ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := population N0 kr knr
  convention := populationConvention

end

end PHOTONQY
