/-
Maxwell–Boltzmann speed distribution and moment ordering — definitions.

Reference (theory card TH-000177): OpenStax, *University Physics Volume 2*,
Section 2.4 "Distribution of Molecular Speeds" (Eqs. 2.15–2.17): normalization,
mean speed, rms speed and most probable speed.

Notation.  For a classical non-relativistic ideal gas at equilibrium with
molecular mass `m > 0` (kg), Boltzmann constant `k_B > 0` (J/K) and temperature
`T > 0` (K) we write `a = m / (2 k_B T)` for the inverse variance parameter of a
single Cartesian velocity component (unit `s² m⁻²`).  Then

  `f(v) = 4π (a/π)^{3/2} v² exp(-a v²)`   (unit `s m⁻¹`, `v ≥ 0` in `m s⁻¹`)

is the scalar speed density, while `g(x) = √(a/π) exp(-a x²)` is the density of
one Cartesian velocity component (unit `s m⁻¹`, `x ∈ ℝ`).  The `v²` factor and
the solid-angle factor `4π` belong to the scalar speed density only.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Sqrt

namespace ChemLean.MBD

open ChemLean.Kernel Real

noncomputable section

/-! ## Parameters -/

/-- Maxwell–Boltzmann inverse-variance parameter `a = m / (2 k_B T)` of a single
Cartesian velocity component; SI unit `s² m⁻²`.  The combination `a v²` is
dimensionless for a speed `v`. -/
def mbParameter (kB m T : ℝ) : ℝ := m / (2 * kB * T)

/-! ## Densities -/

/-- Scalar Maxwell–Boltzmann speed density in terms of the inverse-variance
parameter `a > 0`:
`f(v) = 4π (a/π)^{3/2} v² exp(-a v²)`, a probability density in `v ≥ 0`
(unit `s m⁻¹`). -/
def speedDensity (a v : ℝ) : ℝ :=
  4 * π * (a / π) ^ (3 / 2 : ℝ) * v ^ 2 * exp (-(a * v ^ 2))

/-- Scalar Maxwell–Boltzmann speed density in terms of mass `m`, Boltzmann
constant `k_B` and temperature `T`:
`f(v) = 4π [m/(2π k_B T)]^{3/2} v² exp(-m v²/(2 k_B T))`. -/
def speedDensityMT (kB m T v : ℝ) : ℝ := speedDensity (mbParameter kB m T) v

/-- Density of a single Cartesian velocity component,
`g(x) = √(a/π) exp(-a x²)`, a probability density on `x ∈ ℝ` (unit `s m⁻¹`).
It carries no `v²` factor. -/
def componentDensity (a x : ℝ) : ℝ := sqrt (a / π) * exp (-(a * x ^ 2))

/-- Radial (per-unit-volume) factor of the three-dimensional isotropic
Maxwell–Boltzmann velocity density at radius `v`, `(a/π)^{3/2} exp(-a v²)`.
The speed density is this factor times the shell factor `4π v²`. -/
def radialDensity (a v : ℝ) : ℝ := (a / π) ^ (3 / 2 : ℝ) * exp (-(a * v ^ 2))

/-- Solid-angle shell factor `4π v²` that converts the radial density into the
scalar speed density. -/
def shellFactor (v : ℝ) : ℝ := 4 * π * v ^ 2

/-! ## Characteristic speeds -/

/-- Most probable speed `v_mp = √(2 k_B T / m)`, the unique mode of `f`. -/
def mostProbableSpeed (kB m T : ℝ) : ℝ := sqrt (2 * kB * T / m)

/-- Mean speed `v̄ = √(8 k_B T / (π m))`, the first moment of `f`. -/
def meanSpeed (kB m T : ℝ) : ℝ := sqrt (8 * kB * T / (π * m))

/-- Root-mean-square speed `v_rms = √(3 k_B T / m)`, the square root of the
second moment of `f`. -/
def rmsSpeed (kB m T : ℝ) : ℝ := sqrt (3 * kB * T / m)

/-- Mode of the speed density written through `a = m/(2 k_B T)`: `a^{-1/2}`. -/
def modeSpeedA (a : ℝ) : ℝ := 1 / sqrt a

/-- Mean speed written through `a = m/(2 k_B T)`: `√(4/(π a))`. -/
def meanSpeedA (a : ℝ) : ℝ := sqrt (4 / (π * a))

/-- Root-mean-square speed written through `a = m/(2 k_B T)`: `√(3/(2 a))`. -/
def rmsSpeedA (a : ℝ) : ℝ := sqrt (3 / (2 * a))

/-! ## SI dimension bookkeeping -/

/-- Dimension of a speed: `L·T⁻¹` (`m s⁻¹`). -/
def speedDimension : Dimension := Dimension.velocity

/-- Dimension of a probability density in speed: `T·L⁻¹` (`s m⁻¹`). -/
def speedDensityDimension : Dimension := Dimension.time - Dimension.length

/-- Dimension of the shell factor `4π v²`: `L²` (`m²`). -/
def shellFactorDimension : Dimension := Dimension.volume

end

end ChemLean.MBD
