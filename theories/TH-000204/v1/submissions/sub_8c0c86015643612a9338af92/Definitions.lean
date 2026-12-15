import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units

/-!
# Definitions for TH-000204: Michaelis–Menten steady-state rate law

The local definitions specialize the shared kernel interfaces `RateLaw` and
`SteadyStateApprox` to the single-substrate mechanism
`E + S ⇌ ES → E + P`.  All concentrations and rate constants are real numbers
in coherent SI units; the separate `Dimension` definitions record the unit
bookkeeping checked in `Statements.lean`.
-/

namespace MMKIN

noncomputable section

/-- Michaelis constant `K_M = (k_{-1} + k_cat) / k_1`. -/
def KM (k1 km1 kcat : ℝ) : ℝ := (km1 + kcat) / k1

/-- Dissociation constant `K_d = k_{-1} / k_1` of the enzyme–substrate complex. -/
def Kd (k1 km1 : ℝ) : ℝ := km1 / k1

/-- Catalytic limit `V_max = k_cat e_0`. -/
def Vmax (kcat e0 : ℝ) : ℝ := kcat * e0

/-- Net formation rate of the complex: 
`k_1 (e_0 - x) s - (k_{-1} + k_cat) x`, where `x = [ES]`. -/
def complexNetRate (k1 km1 kcat e0 s x : ℝ) : ℝ :=
  k1 * (e0 - x) * s - (km1 + kcat) * x

/-- The quasi-steady-state complex concentration `[ES] = e_0 s / (K_M + s)`. -/
def complexConcentration (k1 km1 kcat e0 s : ℝ) : ℝ :=
  e0 * s / (KM k1 km1 kcat + s)

/-- Free enzyme concentration `[E] = e_0 - [ES]`. -/
def freeEnzyme (k1 km1 kcat e0 s : ℝ) : ℝ :=
  e0 - complexConcentration k1 km1 kcat e0 s

/-- The hyperbolic Michaelis–Menten rate law `v(s) = V_max s / (K_M + s)`. -/
def mmRate (KM Vmax s : ℝ) : ℝ := Vmax * s / (KM + s)

/-- The same rate law written in terms of the mechanism parameters. -/
def mechanismRate (k1 km1 kcat e0 s : ℝ) : ℝ :=
  mmRate (KM k1 km1 kcat) (Vmax kcat e0) s

/-- Unit and reference-state convention for the initial rate. -/
def velocityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "v"
    unit := "mol m^-3 s^-1"
    reference := "initial rate under QSSA at fixed total enzyme e0" }

/-- Coherent SI concentration unit `mol m^{-3}` used by the card. -/
def molPerCubicMeter : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.concentration :=
  { symbol := "mol m^-3", toSI := 1, toSI_pos := one_pos }

/-- The rate law exposed through the shared kernel `RateLaw` interface. -/
def rateLaw (k1 km1 kcat e0 : ℝ) : ChemLean.Kernel.RateLaw where
  rate := fun s => mechanismRate k1 km1 kcat e0 s
  convention := velocityConvention

/-- The exact QSSA balance packaged as the shared kernel `SteadyStateApprox` marker. -/
def complexSteady (k1 km1 kcat e0 s x : ℝ)
    (h : complexNetRate k1 km1 kcat e0 s x = 0) :
    ChemLean.Kernel.SteadyStateApprox where
  intermediateRate := fun _ => complexNetRate k1 km1 kcat e0 s x
  isSteady := fun _ => h

/-- Dimension of the second-order association rate constant `k_1`. -/
def k1Dimension : ChemLean.Kernel.Dimension :=
  (-ChemLean.Kernel.Dimension.concentration) + (-ChemLean.Kernel.Dimension.time)

/-- Dimension of the first-order constants `k_{-1}` and `k_cat`. -/
def firstOrderDimension : ChemLean.Kernel.Dimension := -ChemLean.Kernel.Dimension.time

/-- Dimension of the rate `v` and of `V_max`. -/
def rateDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.concentration - ChemLean.Kernel.Dimension.time

end

end MMKIN
