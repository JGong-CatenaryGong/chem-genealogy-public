import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Gibbs adsorption isotherm and surface-excess derivative: definitions

This file formalizes the planar equilibrium Gibbs dividing-surface model used by
`TH-000181`.  The thermodynamic potentials are real-valued functions of the
chemical-potential vector at fixed temperature and pressure.  The Gibbs
adsorption equation is encoded at a fixed equilibrium state as the directional
differential

`-dγ = ∑ i, Γ_i dμ_i`,

i.e. along every direction `v` the one-dimensional derivative of
`γ(μ + t • v)` at `t = 0` equals `-∑ i, Γ_i * v_i`.  The activity and ideal
dilute concentration laws are introduced as explicit model structures so that
the logarithmic-slope identities have no hidden hypotheses.
-/

namespace GIBBSADS

open ChemLean.Kernel
open scoped BigOperators

noncomputable section

/-! ## Dimensions, quantities, and unit conventions -/

/-- Surface tension has the dimension of energy per area (`J m^-2`). -/
def surfaceTensionDim : Dimension := Dimension.energy - Dimension.area

/-- Surface-excess amount per area has the dimension of amount per area (`mol m^-2`). -/
def surfaceExcessDim : Dimension := Dimension.amount - Dimension.area

/-- Molar gas constant has the dimension of molar energy per temperature (`J mol^-1 K^-1`). -/
def molarGasConstantDim : Dimension := Dimension.molarEnergy - Dimension.temperature

/-- Surface tension as a dimension-tagged quantity. -/
abbrev SurfaceTension := Quantity surfaceTensionDim

/-- Surface-excess amount per area as a dimension-tagged quantity. -/
abbrev SurfaceExcessAmount := Quantity surfaceExcessDim

/-- Chemical potential as a dimension-tagged quantity. -/
abbrev ChemicalPotential := Quantity Dimension.molarEnergy

/-- Bulk concentration as a dimension-tagged quantity. -/
abbrev Concentration := Quantity Dimension.concentration

/-- Dimensionless thermodynamic activity as a dimension-tagged quantity. -/
abbrev Activity := Quantity Dimension.dimensionless

/-- Molar gas constant as a dimension-tagged quantity. -/
abbrev MolarGasConstant := Quantity molarGasConstantDim

/-- Unit and reference-state convention for surface tension `γ`. -/
def surfaceTensionConvention : QuantityConvention :=
  { symbol := "γ"
    unit := "J m^-2"
    reference := "planar two-phase interface at fixed T, p and fixed dividing surface" }

/-- Unit and reference-state convention for surface excess `Γ_i`. -/
def surfaceExcessConvention : QuantityConvention :=
  { symbol := "Γ_i"
    unit := "mol m^-2"
    reference := "surface excess n_i^σ / A with a fixed dividing surface" }

/-- Unit and reference-state convention for chemical potential `μ_i`. -/
def chemicalPotentialConvention : QuantityConvention :=
  { symbol := "μ_i"
    unit := "J mol^-1"
    reference := "equilibrium bulk chemical potential at fixed T" }

/-- Unit and reference-state convention for bulk concentration `C_i`. -/
def concentrationConvention : QuantityConvention :=
  { symbol := "C_i"
    unit := "mol m^-3"
    reference := "bulk concentration of an ideal dilute solute" }

/-- Unit and reference-state convention for dimensionless activity `a_i`. -/
def activityConvention : QuantityConvention :=
  { symbol := "a_i"
    unit := "1"
    reference := "dimensionless activity, a_i = exp ((μ_i - μ_i°) / (R T))" }

/-- Unit and reference-state convention for the molar gas constant `R`. -/
def molarGasConstantConvention : QuantityConvention :=
  { symbol := "R"
    unit := "J mol^-1 K^-1"
    reference := "positive molar gas constant" }

/-! ## Basic Gibbs dividing-surface definitions -/

/-- The surface-excess amount per area, `Γ_i = n_i^σ / A`.

The dividing surface is part of the data through the surface amounts `n_i^σ`;
changing the dividing surface changes `n_i^σ` while the interface area `A` is
fixed. -/
def surfaceExcessDensity {ι : Type*} (nSigma : ι → ℝ) (A : ℝ) (i : ι) : ℝ :=
  nSigma i / A

/-- The Gibbs adsorption differential at a fixed equilibrium state.

For every tangent direction `v` in chemical-potential space, the one-dimensional
derivative of `γ(μ + t • v)` at `t = 0` is `-∑ i, Γ_i * v_i`.  This is the
coordinate-free form of `-dγ = ∑ i, Γ_i dμ_i` at the declared state `μ`. -/
def HasGibbsAdsorptionDifferential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : (ι → ℝ) → ℝ) (Γ : ι → ℝ) (μ : ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, HasDerivAt (fun t : ℝ => γ (μ + t • v)) (-∑ i, Γ i * v i) 0

/-- A planar equilibrium two-phase interface with a fixed dividing surface.

The fields `R`, `T`, `P`, and `area` are positive real values in coherent SI
units.  `dividingSurface` records the fixed dividing-surface choice; `nSigma`
are the surface-excess amounts relative to that choice and `excess` is
`n_i^σ / A`.  `gamma` is surface tension as a function of the chemical
potentials at fixed `T`, `p`, and dividing surface.  The field `isotherm` is the
explicit Gibbs adsorption differential at the equilibrium state `mu`. -/
structure PlanarInterface (ι : Type*) [Fintype ι] [DecidableEq ι] where
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  P : ℝ
  P_pos : 0 < P
  area : ℝ
  area_pos : 0 < area
  dividingSurface : ℝ
  nSigma : ι → ℝ
  gamma : (ι → ℝ) → ℝ
  mu : ι → ℝ
  isotherm : HasGibbsAdsorptionDifferential gamma
    (fun i => surfaceExcessDensity nSigma area i) mu

namespace PlanarInterface

/-- The surface-excess density vector `Γ_i = n_i^σ / A` of an interface. -/
abbrev excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) : ι → ℝ :=
  fun i => surfaceExcessDensity I.nSigma I.area i

end PlanarInterface

/-- Activity parametrization of the chemical potentials at fixed `T`:
`μ_i = μ_i° + R T ln a_i`, with dimensionless `a_i > 0`. -/
structure ActivityModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) where
  muStd : ι → ℝ
  activity : ι → ℝ
  activity_pos : ∀ i, 0 < activity i
  mu_eq : ∀ i, I.mu i = muStd i + I.R * I.T * Real.log (activity i)

/-- Ideal dilute solute relation `a_i = K_i C_i`, with positive proportionality
constant `K_i > 0` and positive bulk concentration `C_i > 0`. -/
structure DiluteConcentrationModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) where
  K : ι → ℝ
  K_pos : ∀ i, 0 < K i
  C : ι → ℝ
  C_pos : ∀ i, 0 < C i
  activity_eq : ∀ i, A.activity i = K i * C i

/-- The slice of `γ` along species `i`'s logarithmic activity variable
`u = ln a_i`, with all other chemical potentials `μ_{j ≠ i}` held fixed at the
declared equilibrium state. -/
def logActivitySlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) (u : ℝ) : ℝ :=
  I.gamma (Function.update I.mu i (A.muStd i + I.R * I.T * u))

/-- Shifted standard chemical potential after substituting `ln a_i = ln K_i + ln C_i`. -/
def shiftedMuStd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) : ℝ :=
  A.muStd i + I.R * I.T * Real.log (D.K i)

/-- The slice of `γ` along species `i`'s logarithmic concentration variable
`u = ln C_i`, with pressure and all other concentrations `C_{j ≠ i}` held fixed. -/
def logConcentrationSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) (u : ℝ) : ℝ :=
  I.gamma (Function.update I.mu i (shiftedMuStd I A D i + I.R * I.T * u))

/-- The measurable logarithmic activity slope
`(∂γ / ∂ ln a_i)_{T, μ_{j≠i}}` at the declared equilibrium state. -/
def activityLogSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) : ℝ :=
  deriv (logActivitySlice I A i) (Real.log (A.activity i))

/-- The measurable logarithmic concentration slope
`(∂γ / ∂ ln C_i)_{T,p,C_{j≠i}}` at the declared equilibrium state. -/
def concentrationLogSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) : ℝ :=
  deriv (logConcentrationSlice I A D i) (Real.log (D.C i))

/-! ## Binary dividing-surface convention -/

/-- In a binary solution, index `0` is the solvent. -/
def solventIndex : Fin 2 := 0

/-- In a binary solution, index `1` is the solute. -/
def soluteIndex : Fin 2 := 1

/-- Relative-excess convention for a binary solution: the dividing surface is
chosen so that the solvent surface excess vanishes. -/
def ZeroSolventExcess (I : PlanarInterface (Fin 2)) : Prop :=
  I.excess solventIndex = 0

end

end GIBBSADS
