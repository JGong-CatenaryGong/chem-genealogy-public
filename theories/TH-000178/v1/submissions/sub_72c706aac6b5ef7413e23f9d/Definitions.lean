import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fugacity coefficient and thermodynamic activity: definitions

This file formalizes a pure gas on one fixed isotherm.  Real numbers are
coherent-SI numerical values: pressure and fugacity are in pascals, molar
chemical potential in joules per mole, and molar volume in cubic metres per
mole.  The dimension tags and unit conventions reuse `kernel-1.0.0`.

The differential definition of fugacity is encoded without assuming any extra
primitive derivative for `Real.log ∘ fugacity`: at every positive pressure the
function `μ - R*T*log(f)` has derivative zero.  Together with the explicitly
 declared molar-volume derivative of `μ`, this entails the logarithmic fugacity
derivative proved in `Statements.lean`.
-/

namespace ACT

open ChemLean.Kernel
open Filter
open scoped Topology

noncomputable section

/-! ## Shared dimensions and conventions -/

/-- Dimension of the molar gas constant, $\mathrm{J\,mol^{-1}\,K^{-1}}$. -/
def molarGasConstantDim : Dimension := Dimension.molarEnergy - Dimension.temperature

/-- Dimension-tagged pressure values; calculus uses their real numerical values. -/
abbrev Pressure := Quantity Dimension.pressure

/-- Dimension-tagged fugacity values, with the same dimension as pressure. -/
abbrev Fugacity := Quantity Dimension.pressure

/-- Dimension-tagged molar chemical-potential values. -/
abbrev ChemicalPotential := Quantity Dimension.molarEnergy

/-- Dimension-tagged molar-volume values. -/
abbrev MolarVolume := Quantity Dimension.molarVolume

/-- Dimension-tagged molar gas-constant values. -/
abbrev MolarGasConstant := Quantity molarGasConstantDim

/-- Dimension-tagged dimensionless values, used for $\phi$, $Z$, and $a$. -/
abbrev DimensionlessQuantity := Quantity Dimension.dimensionless

/-- Unit and low-pressure reference convention for fugacity. -/
def fugacityConvention : QuantityConvention :=
  { symbol := "f"
    unit := "Pa"
    reference := "positive pure-gas fugacity at fixed T; f/P tends to 1 as P tends to 0 from above" }

/-- Unit and reference convention for the dimensionless fugacity coefficient. -/
def fugacityCoefficientConvention : QuantityConvention :=
  { symbol := "phi"
    unit := "1"
    reference := "phi = f/P on the same fixed pure-gas isotherm" }

/-- Unit and fixed-reference-pressure convention for thermodynamic activity. -/
def activityConvention : QuantityConvention :=
  { symbol := "a"
    unit := "1"
    reference := "a = f/P° with one fixed positive ideal-gas reference pressure P°" }

/-- Unit convention for the compression factor. -/
def compressionFactorConvention : QuantityConvention :=
  { symbol := "Z"
    unit := "1"
    reference := "Z = P*Vm/(R*T) at fixed T" }

/-- Unit convention for the positive molar gas constant. -/
def molarGasConstantConvention : QuantityConvention :=
  { symbol := "R"
    unit := "J mol^-1 K^-1"
    reference := "positive molar gas constant" }

/-! ## Pure-gas functions -/

/-- The dimensionless fugacity coefficient $\phi(P)=f(P)/P$. -/
def fugacityCoefficient (f : ℝ → ℝ) (P : ℝ) : ℝ := f P / P

/-- Dimensionless activity relative to the fixed reference pressure $P^\circ$. -/
def thermodynamicActivity (f : ℝ → ℝ) (Pstd P : ℝ) : ℝ := f P / Pstd

/-- The compression factor $Z(P)=P V_m(P)/(RT)$ on a fixed isotherm. -/
def compressionFactor (R T : ℝ) (Vm : ℝ → ℝ) (P : ℝ) : ℝ :=
  P * Vm P / (R * T)

/-- Residual molar volume $V_m-RT/P$, written using coherent-SI numerical values. -/
def residualMolarVolume (R T : ℝ) (Vm : ℝ → ℝ) (P : ℝ) : ℝ :=
  Vm P - R * T / P

/-- The residual-volume integrand $(Z(P)-1)/P$. -/
def residualVolumeIntegrand (Z : ℝ → ℝ) (P : ℝ) : ℝ := (Z P - 1) / P

/-! ## Explicit equilibrium pure-gas isotherm interface -/

/-- A pure real gas at fixed positive temperature.

The fields are part of the theorem interface, not hidden typeclass assumptions:
`molarVolume_deriv` is $(\partial\mu/\partial P)_T=V_m$;
`fugacity_differential` is $d\mu-RT\,d\log f=0$; and
`lowPressure_limit` is the one-sided ideal-gas limit $f/P\to1$.
All quantified pressure premises are restricted to $P>0$. -/
structure PureGasIsotherm where
  R : ℝ
  T : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  mu : ℝ → ℝ
  fugacity : ℝ → ℝ
  molarVolume : ℝ → ℝ
  fugacity_pos : ∀ {P : ℝ}, 0 < P → 0 < fugacity P
  molarVolume_deriv : ∀ {P : ℝ}, 0 < P → HasDerivAt mu (molarVolume P) P
  fugacity_differential : ∀ {P : ℝ}, 0 < P →
    HasDerivAt (fun p : ℝ => mu p - R * T * Real.log (fugacity p)) 0 P
  lowPressure_limit : Tendsto (fun p : ℝ => fugacity p / p) (𝓝[>] 0) (𝓝 1)

namespace PureGasIsotherm

/-- Fugacity coefficient associated with a pure-gas isotherm. -/
abbrev phi (G : PureGasIsotherm) : ℝ → ℝ := fugacityCoefficient G.fugacity

/-- Activity associated with a pure-gas isotherm and reference pressure. -/
abbrev activity (G : PureGasIsotherm) (Pstd : ℝ) : ℝ → ℝ :=
  thermodynamicActivity G.fugacity Pstd

/-- Compression factor associated with a pure-gas isotherm. -/
abbrev Z (G : PureGasIsotherm) : ℝ → ℝ :=
  compressionFactor G.R G.T G.molarVolume

/-- Residual-volume integrand associated with a pure-gas isotherm. -/
abbrev residualIntegrand (G : PureGasIsotherm) : ℝ → ℝ :=
  residualVolumeIntegrand G.Z

/-- The fixed-T standard chemical potential normalized at `Pstd`:
$\mu^\circ=\mu(P^\circ)-RT\log(f(P^\circ)/P^\circ)$.
The zero differential of $\mu-RT\log f$ makes this an integration constant. -/
def standardChemicalPotential (G : PureGasIsotherm) (Pstd : ℝ) : ℝ :=
  G.mu Pstd - G.R * G.T * Real.log (G.activity Pstd Pstd)

end PureGasIsotherm

end

end ACT
