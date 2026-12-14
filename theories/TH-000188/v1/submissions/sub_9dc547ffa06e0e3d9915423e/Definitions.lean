import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-!
# Definitions for the Cottrell potential-step diffusion current (TH-000188)

The Theory Card describes a large planar electrode at `x = 0` in contact with a
semi-infinite quiescent solution `x ≥ 0`.  The electroactive species has bulk
concentration `c_b > 0` and constant diffusion coefficient `D > 0`.  The ideal
potential step imposes zero surface concentration for `t > 0`.  The error
function is defined by the integral formula on the card:
`erf z = 2 / √π * ∫_0^z exp(-s^2) ds`.

The profile, surface gradient, diffusion flux, current and accumulated charge
are defined explicitly below.  Unit conventions are carried by
`ChemLean.Kernel.QuantityConvention`, and the Faraday constant is taken from
`ChemLean.Kernel.PhysicalConstants` rather than reintroduced as a new constant.
-/

namespace COTTRELL

open Real MeasureTheory
open scoped Interval

noncomputable section

/-- The error function in the card's normalization:
`erf z = 2 / √π * ∫_0^z exp(-s^2) ds`. -/
def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2))

/-- Pointwise derivative of `erf`: `2 / √π * exp(-z^2)`. -/
def erfDeriv (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp (-(z ^ 2))

/-- Data of the planar semi-infinite diffusion-limited potential-step model.

`n` is the dimensionless number of electrons transferred per reaction event,
`A` is the planar electrode area, `cb` is the bulk concentration, and `D` is the
constant diffusion coefficient.  All positivity conditions are explicit fields;
`constants` supplies the Faraday constant `F` from the shared kernel. -/
structure CottrellModel where
  constants : ChemLean.Kernel.PhysicalConstants
  n : ℝ
  n_pos : 0 < n
  A : ℝ
  A_pos : 0 < A
  cb : ℝ
  cb_pos : 0 < cb
  D : ℝ
  D_pos : 0 < D
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "c(x,t), D, i(t), Q(t)"
    unit := "coherent SI: mol m^-3, m^2 s^-1, A, C"
    reference :=
      "planar electrode at x = 0; semi-infinite quiescent solution x >= 0; bulk concentration cb before the step" }

namespace CottrellModel

/-- Dimensionless diffusion similarity variable `u = x / (2 √(D t))`. -/
def diffusionArgument (M : CottrellModel) (x t : ℝ) : ℝ :=
  x / (2 * Real.sqrt (M.D * t))

/-- Concentration profile for `t > 0`: `c(x,t) = c_b erf(x / (2 √(D t)))`. -/
def interiorProfile (M : CottrellModel) (x t : ℝ) : ℝ :=
  M.cb * erf (M.diffusionArgument x t)

/-- Full concentration profile including the initial slice `t = 0`.

For `t > 0` this is the card's similarity solution.  At `t = 0` it realizes the
initial condition `c(x,0) = c_b` for `x > 0` together with the boundary value
`c(0,0) = 0`. -/
def profile (M : CottrellModel) (x t : ℝ) : ℝ :=
  if t = 0 then (if x = 0 then 0 else M.cb) else M.interiorProfile x t

/-- Surface concentration gradient at `x = 0`: `(∂c/∂x)_{x=0}`. -/
def surfaceGradient (M : CottrellModel) (t : ℝ) : ℝ :=
  deriv (fun x => M.profile x t) 0

/-- Diffusional flux magnitude `D (∂c/∂x)_{x=0}` in `mol m^-2 s^-1`. -/
def diffusionFlux (M : CottrellModel) (t : ℝ) : ℝ :=
  M.D * M.surfaceGradient t

/-- Faradaic current magnitude `i(t) = n F A D (∂c/∂x)_{x=0}`. -/
def current (M : CottrellModel) (t : ℝ) : ℝ :=
  M.n * M.constants.F * M.A * M.diffusionFlux t

/-- Accumulated faradaic charge `Q(t) = ∫_0^t i(τ) dτ`. -/
def charge (M : CottrellModel) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, M.current τ

/-- The time-independent coefficient in `i(t) √t`, equal in value to
`n F A c_b √(D/π)`. -/
def constantK (M : CottrellModel) : ℝ :=
  M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / Real.pi)

end CottrellModel

end

end COTTRELL
