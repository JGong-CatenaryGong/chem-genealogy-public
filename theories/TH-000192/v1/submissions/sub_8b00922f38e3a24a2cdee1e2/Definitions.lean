/-
# Stokes–Einstein mobility relation: definitions

Theory `TH-000192` (`STOKESE`).  This file fixes the vocabulary of the dilute
no-slip spherical Brownian-particle continuum model.

Model parameters:

* `a > 0` — hydrodynamic radius in metres;
* `eta > 0` — dynamic viscosity of the Newtonian solvent in `Pa s`;
* `T > 0` — absolute temperature in kelvin;
* `kB > 0` — Boltzmann constant, taken from the shared kernel record
  `ChemLean.Kernel.PhysicalConstants`.

The Stokes drag coefficient `ζ = 6 π η a` (`kg s⁻¹`) yields the drag magnitude
`F_d = ζ v` (`N`) at speed `v`; the translational mobility is
`μ_mob = ζ⁻¹` (`s kg⁻¹`); the Einstein diffusivity is
`D = k_B T μ_mob` (`m² s⁻¹`); and the free three-dimensional diffusive
mean-squared displacement is `⟨|X_t − X_0|²⟩ = 6 D t` (`m²`).

Dimensions are recorded with kernel `ChemLean.Kernel.Dimension`, and the three
units named in the theory card (`Pa s`, `s kg⁻¹`, `m² s⁻¹`) are recorded as
kernel `ChemLean.Kernel.SIUnit` values with coherent-SI factor 1.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ChemLean.STOKESE

open ChemLean.Kernel

noncomputable section

/-! ### Model record -/

/-- Data of an isolated rigid sphere in a dilute Newtonian solvent under the
creeping no-slip Stokes model.  Positivity of `a`, `eta`, `T`, and of the
Boltzmann constant in `constants` is carried by explicit fields and exported by
the projections `System.ha`, `System.heta`, `System.hT`, `System.kB_pos`. -/
structure System where
  /-- Shared kernel constants; `constants.kB > 0` is Boltzmann's constant. -/
  constants : PhysicalConstants
  /-- Hydrodynamic radius `a > 0` in metres. -/
  a : ℝ
  /-- Dynamic viscosity `eta > 0` in `Pa s`. -/
  eta : ℝ
  /-- Absolute temperature `T > 0` in kelvin. -/
  T : ℝ
  ha : 0 < a
  heta : 0 < eta
  hT : 0 < T

namespace System

/-- Boltzmann constant of the model, read from the shared kernel record. -/
def kB (M : System) : ℝ := M.constants.kB

theorem kB_pos (M : System) : 0 < M.kB := M.constants.kB_pos

theorem kB_ne_zero (M : System) : M.kB ≠ 0 := ne_of_gt M.kB_pos

end System

/-! ### Stokes drag, mobility, diffusivity and mean-squared displacement -/

/-- Stokes drag coefficient `ζ = 6 π η a` in `kg s⁻¹`. -/
def stokesCoefficient (a eta : ℝ) : ℝ := 6 * Real.pi * eta * a

/-- Stokes drag magnitude `F_d = ζ v = 6 π η a v` in newtons at speed `v`. -/
def dragForce (a eta v : ℝ) : ℝ := stokesCoefficient a eta * v

/-- Translational mobility `μ_mob = ζ⁻¹ = (6 π η a)⁻¹` in `s kg⁻¹`. -/
def mobility (a eta : ℝ) : ℝ := (stokesCoefficient a eta)⁻¹

/-- Einstein diffusivity `D = k_B T μ_mob` in `m² s⁻¹`. -/
def diffusivity (kB T a eta : ℝ) : ℝ := kB * T * mobility a eta

/-- Closed-form Stokes–Einstein diffusivity `k_B T / (6 π η a)` in `m² s⁻¹`. -/
def einsteinDiffusivity (kB T a eta : ℝ) : ℝ :=
  kB * T / (6 * Real.pi * eta * a)

/-- Free three-dimensional diffusive mean-squared displacement
`⟨|X_t − X_0|²⟩ = 6 D t` in `m²`. -/
def meanSquaredDisplacement (D t : ℝ) : ℝ := 6 * D * t

/-- Closed-form long-time mean-squared displacement
`k_B T t / (π η a)` in `m²`. -/
def einsteinMsd (kB T a eta t : ℝ) : ℝ :=
  kB * T * t / (Real.pi * eta * a)

/-- Temperature-proportionality factor `k_B / (6 π η a)` in `D = c T`. -/
def temperatureSlope (kB a eta : ℝ) : ℝ := kB / (6 * Real.pi * eta * a)

/-- Inverse-proportionality constant `k_B T / (6 π)` in `D · (η a) = c`. -/
def inverseEtaAConstant (kB T : ℝ) : ℝ := kB * T / (6 * Real.pi)

/-! ### Dimensions and units (kernel `Dimension` / `SIUnit`) -/

/-- SI dimension of dynamic viscosity: `Pa s = M L⁻¹ T⁻¹`. -/
def viscosityDimension : Dimension := Dimension.pressure + Dimension.time

/-- SI dimension of the Stokes drag coefficient `ζ = 6 π η a`: `kg s⁻¹ = M T⁻¹`. -/
def dragCoefficientDimension : Dimension := Dimension.force - Dimension.velocity

/-- SI dimension of translational mobility: `s kg⁻¹ = M⁻¹ T`. -/
def mobilityDimension : Dimension := Dimension.velocity - Dimension.force

/-- SI dimension of diffusivity: `m² s⁻¹ = L² T⁻¹`. -/
def diffusivityDimension : Dimension := Dimension.area - Dimension.time

/-- Unit `Pa s` for dynamic viscosity. -/
def pascalSecond : SIUnit viscosityDimension := ⟨"Pa s", 1, by norm_num⟩

/-- Unit `s kg⁻¹` for translational mobility. -/
def secondPerKilogram : SIUnit mobilityDimension := ⟨"s kg^-1", 1, by norm_num⟩

/-- Unit `m² s⁻¹` for diffusivity. -/
def squareMeterPerSecond : SIUnit diffusivityDimension := ⟨"m^2 s^-1", 1, by norm_num⟩

end

end ChemLean.STOKESE