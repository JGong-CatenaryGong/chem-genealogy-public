import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.NormNum

/-!
# Lindemann mechanism: definitions

This file formalizes the steady-state Lindemann mechanism

$$A + M \xrightleftharpoons[k_{-1}]{k_1} A^* + M, \qquad
A^* \xrightarrow{k_2} P.$$

The shared kernel supplies the SI dimension algebra (`ChemLean.Kernel.Dimensions`),
unit conventions (`ChemLean.Kernel.Units`), and the steady-state marker interface
(`ChemLean.Kernel.Kinetics`).  Numerical values are coherent-SI real values:
concentrations in `mol m^-3`, bimolecular rate constants in `m^3 mol^-1 s^-1`,
unimolecular rate coefficients in `s^-1`, and the product formation rate in
`mol m^-3 s^-1`.
-/

namespace LINDEMANN

open ChemLean.Kernel

noncomputable section

/-! ## Dimensions, units, and conventions -/

/-- Dimension of a bimolecular rate constant `k_1` or `k_{-1}`:
`m^3 mol^-1 s^-1`, i.e. inverse concentration times inverse time. -/
def bimolecularRateConstantDim : Dimension :=
  -Dimension.concentration - Dimension.time

/-- Dimension of a unimolecular rate coefficient `k_2` or `k_uni`: `s^-1`. -/
def unimolecularRateConstantDim : Dimension :=
  -Dimension.time

/-- Dimension of product formation rate `v`: `mol m^-3 s^-1`. -/
def productRateDim : Dimension :=
  Dimension.concentration - Dimension.time

/-- Concentration values tagged with the shared kernel concentration dimension. -/
abbrev Concentration := Quantity Dimension.concentration

/-- Bimolecular rate-constant values tagged with `m^3 mol^-1 s^-1`. -/
abbrev BimolecularRateConstant := Quantity bimolecularRateConstantDim

/-- Unimolecular rate-coefficient values tagged with `s^-1`. -/
abbrev UnimolecularRateConstant := Quantity unimolecularRateConstantDim

/-- Product-rate values tagged with `mol m^-3 s^-1`. -/
abbrev ProductRate := Quantity productRateDim

/-- Coherent SI concentration unit `mol m^-3`. -/
def molePerCubicMeter : SIUnit Dimension.concentration :=
  { symbol := "mol m^-3", toSI := 1, toSI_pos := by norm_num }

/-- Convention for concentrations `[A]`, `[M]`, and `[A*]`. -/
def concentrationConvention : QuantityConvention :=
  { symbol := "[X]"
    unit := "mol m^-3"
    reference := "coherent SI concentration in a homogeneous, well-mixed reactor" }

/-- Convention for the bimolecular activation and deactivation coefficients. -/
def bimolecularRateConstantConvention : QuantityConvention :=
  { symbol := "k_1, k_{-1}"
    unit := "m^3 mol^-1 s^-1"
    reference := "second-order collisional activation and deactivation" }

/-- Convention for the product-formation and effective unimolecular coefficients. -/
def unimolecularRateConstantConvention : QuantityConvention :=
  { symbol := "k_uni, k_2"
    unit := "s^-1"
    reference := "first-order product formation or effective unimolecular coefficient" }

/-- Convention for the steady-state product formation rate. -/
def productRateConvention : QuantityConvention :=
  { symbol := "v"
    unit := "mol m^-3 s^-1"
    reference := "steady-state product formation rate at fixed collision-partner concentration" }

/-! ## Mechanism parameters and rate expressions -/

/-- The three positive rate constants of the Lindemann mechanism.

`k1` is the activation coefficient for `A + M -> A* + M`, `km1` is the
deactivation coefficient for `A* + M -> A + M` (written `k_{-1}` in the card),
and `k2` is the product-formation coefficient for `A* -> P`.  Positivity is
stored explicitly as structure fields and unpacked by
`LINDEMANN.LindemannMechanism.unpack`. -/
structure LindemannMechanism where
  k1 : ℝ
  km1 : ℝ
  k2 : ℝ
  k1_pos : 0 < k1
  km1_pos : 0 < km1
  k2_pos : 0 < k2

/-- Net production rate of `A*` in the elementary mechanism:
`k_1 [A][M] - k_{-1}[A*][M] - k_2[A*]`. -/
def intermediateNetRate (mech : LindemannMechanism) (A Astar M : ℝ) : ℝ :=
  mech.k1 * A * M - mech.km1 * Astar * M - mech.k2 * Astar

/-- Steady-state concentration of `A*` obtained from
`k_1 [A][M] = (k_{-1}[M] + k_2)[A*]`. -/
def steadyStateIntermediate (mech : LindemannMechanism) (A M : ℝ) : ℝ :=
  mech.k1 * A * M / (mech.km1 * M + mech.k2)

/-- Effective unimolecular rate coefficient
`k_uni([M]) = k_1 k_2 [M] / (k_{-1}[M] + k_2)`. -/
def effectiveRateCoefficient (mech : LindemannMechanism) (M : ℝ) : ℝ :=
  mech.k1 * mech.k2 * M / (mech.km1 * M + mech.k2)

/-- Steady-state product formation rate `v = k_2 [A*]_ss`
in `mol m^-3 s^-1`. -/
def productRate (mech : LindemannMechanism) (A M : ℝ) : ℝ :=
  mech.k2 * steadyStateIntermediate mech A M

end

end LINDEMANN
