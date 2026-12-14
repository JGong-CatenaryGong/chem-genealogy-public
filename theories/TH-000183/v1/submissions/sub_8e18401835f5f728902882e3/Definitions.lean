import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# FIRSTORDER — first-order integrated rate law

Deterministic closed single-channel first-order loss of a species `A`:
`dC/dt = -k C`, `C(0) = C₀`, solution `C₀ e^{-kt}`, log law, half-life
`ln 2 / k` independent of `C₀`, and mean exponential residence time `1/k`.

The half-life definition is reused from `ChemLean.Kernel.Kinetics`
(`ArrheniusInterface.firstOrderHalfLife`); this module does not redefine it.

Units: concentration in mol·m⁻³, time in s, `k` in s⁻¹.
-/

namespace FIRSTORDER

/-- Concentration trajectory of a first-order loss, `C(t) = C₀ e^{-kt}`. -/
noncomputable def conc (C0 k t : ℝ) : ℝ := C0 * Real.exp (-(k * t))

/-- Half-life `t_{1/2} = ln 2 / k`, reusing the kernel convention. -/
noncomputable def halfLife (k : ℝ) : ℝ :=
  ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife k

/-- Survival factor `S(t) = e^{-kt}`. -/
noncomputable def survival (k t : ℝ) : ℝ := Real.exp (-(k * t))

/-- Logarithmic concentration law `ln [C(t)/C₀]`. -/
noncomputable def logRatio (C : ℝ → ℝ) (C0 k t : ℝ) : ℝ := Real.log (C t / C0)

/-- Mean exponential residence time `1/k`. -/
noncomputable def meanResidence (k : ℝ) : ℝ := 1 / k

/-- Exponential residence-time density `k e^{-kt}` for `t ≥ 0`. -/
noncomputable def residenceDensity (k t : ℝ) : ℝ := k * Real.exp (-(k * t))

/-- Mean residence time as the first moment of the exponential density. -/
noncomputable def meanResidenceIntegral (k : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t * residenceDensity k t

/-- Concentration dimension `mol·m⁻³ = N·L⁻³`. -/
def concentrationDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.amount + ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.length (-3)

/-- First-order rate constant dimension `s⁻¹`. -/
def rateConstantDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.frequency

def concentrationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "C", unit := "mol/m^3", reference := "homogeneous closed reactor" }

def rateConstantConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k", unit := "1/s", reference := "time-independent first-order coefficient" }

end FIRSTORDER
