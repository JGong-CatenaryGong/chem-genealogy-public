/-
# Binary regular solution: definitions

This file fixes the vocabulary of the symmetric binary regular-solution model
`REGSOL` (ChemLean theory `TH-000180`).

For one mole of a binary mixture at temperature `T` and mole fraction `x` of one
component, the molar Gibbs energy of mixing is

`g(x,T) = R T (x log x + (1 - x) log (1 - x)) + W x (1 - x)`   [J / mol],

with `R` the gas constant taken from the shared kernel record
`ChemLean.Kernel.PhysicalConstants` and `W` a constant interaction parameter in
the same units.  The composition variable is restricted to the open interval
`(0,1)`; `T` is required to be positive wherever it is used as a temperature.

The file also records the first derivative `g'`, the curvature `g''`, the upper
critical temperature `T_c = W/(2R)`, the critical composition `1/2` and the two
spinodal compositions `x_± = (1 ± sqrt(1 - T/T_c))/2`.

## Conventions

* `g` is a *molar* energy, `J mol⁻¹`; `curvature` therefore has units `J mol⁻¹`
  as well, because the differentiation variable `x` is dimensionless.
* `W` is taken to be independent of composition and temperature (regular-solution
  assumption) and is expressed in `J mol⁻¹`.
* The reference state is the pure-component standard state at the same `T`; only
  the *mixing* part of the Gibbs energy is modelled here.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemLean.REGSOL

open ChemLean.Kernel

/-- Data of the symmetric binary regular-solution model: the shared-kernel gas
constant `R > 0` together with a constant interaction parameter `W` (`J mol⁻¹`). -/
structure Model where
  /-- Gas constant and the other CODATA-style constants of the shared kernel. -/
  constants : PhysicalConstants
  /-- Composition- and temperature-independent interaction parameter `W`. -/
  W : ℝ

namespace Model

/-- The gas constant used by the model. -/
def gasConstant (M : Model) : ℝ := M.constants.R

theorem gasConstant_pos (M : Model) : 0 < M.gasConstant := M.constants.R_pos

theorem gasConstant_ne_zero (M : Model) : M.gasConstant ≠ 0 := ne_of_gt M.gasConstant_pos

/-- Twice the gas constant is nonzero (used to clear `2R` denominators). -/
theorem two_gasConstant_ne_zero (M : Model) : 2 * M.gasConstant ≠ 0 := by
  have h := M.gasConstant_pos
  positivity

end Model

/-- Ideal configurational entropy shape `x log x + (1 - x) log (1 - x)`.
It is the dimensionless factor multiplying `R T` in the entropy of random mixing. -/
noncomputable def entropyShape (x : ℝ) : ℝ :=
  x * Real.log x + (1 - x) * Real.log (1 - x)

/-- Ideal random-mixing contribution `R T (x log x + (1 - x) log (1 - x))`. -/
noncomputable def idealMixing (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T * entropyShape x

/-- Symmetric interaction contribution `W x (1 - x)`. -/
def interactionMixing (M : Model) (x : ℝ) : ℝ :=
  M.W * (x * (1 - x))

/-- Molar Gibbs energy of mixing
`g(x,T) = R T (x log x + (1-x) log (1-x)) + W x (1-x)` in `J mol⁻¹`. -/
noncomputable def mixingGibbs (M : Model) (T x : ℝ) : ℝ :=
  idealMixing M T x + interactionMixing M x

/-- First derivative of the mixing free energy with respect to composition:
`g'(x,T) = R T (log x - log (1-x)) + W (1 - 2x)`.

On `(0,1)` this is the same as `R T log (x/(1-x)) + W (1-2x)`, since
`log x - log (1 - x) = log (x/(1-x))` there. -/
noncomputable def slope (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T * (Real.log x - Real.log (1 - x)) + M.W * (1 - 2 * x)

/-- Curvature (second derivative with respect to composition) of the mixing free
energy: `g''(x,T) = R T / (x (1-x)) - 2 W`.  The formula is *defined* here and
*derived* in `Proofs/Derivative.lean`. -/
noncomputable def curvature (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T / (x * (1 - x)) - 2 * M.W

/-- Upper critical temperature `T_c = W / (2 R)`. -/
noncomputable def criticalTemperature (M : Model) : ℝ :=
  M.W / (2 * M.constants.R)

/-- Critical composition `x_c = 1/2`. -/
noncomputable def criticalComposition : ℝ := 1 / 2

theorem criticalComposition_mem : criticalComposition ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num [criticalComposition]

/-- Upper spinodal composition `x_+ = (1 + sqrt(1 - T/T_c)) / 2`. -/
noncomputable def spinodalUpper (M : Model) (T : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - T / criticalTemperature M)) / 2

/-- Lower spinodal composition `x_- = (1 - sqrt(1 - T/T_c)) / 2`. -/
noncomputable def spinodalLower (M : Model) (T : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - T / criticalTemperature M)) / 2

/-- The spinodal half-width `sqrt(1 - T/T_c)`; zero exactly at `T = T_c`. -/
noncomputable def spinodalHalfWidth (M : Model) (T : ℝ) : ℝ :=
  Real.sqrt (1 - T / criticalTemperature M)

theorem spinodalUpper_eq (M : Model) (T : ℝ) :
    spinodalUpper M T = (1 + spinodalHalfWidth M T) / 2 := rfl

theorem spinodalLower_eq (M : Model) (T : ℝ) :
    spinodalLower M T = (1 - spinodalHalfWidth M T) / 2 := rfl

end ChemLean.REGSOL
