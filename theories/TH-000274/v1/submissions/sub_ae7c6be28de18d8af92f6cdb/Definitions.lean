import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Definitions for the Flory–Rehner isotropic gel-swelling equilibrium (TH-000274)

The model keeps a dry-reference volume `V0`, a solvent molar volume `V1bar`, an
effective network-chain amount per dry volume `nu_e`, a dimensionless
interaction parameter `chi`, a temperature `T`, and a pressure `p` held fixed.
For an isotropic state with polymer volume fraction `φ ∈ (0,1)` the swollen
volume and solvent molecule number are

`V = V0 / φ`,  `N1 = (NA * V0 / V1bar) * (φ⁻¹ - 1)`,

which encodes the additive-volume convention `V = V0 + (N1 / NA) * V1bar`.
The mixing and elastic free energies are the two contributions of the Theory
Card; the isotropic elastic expression is displayed after substituting
`α_i = φ^(-1/3)`, and its equivalence with the general `α_i` expression is
proved in `Statements.lean`.
-/

namespace FRSWELL

open Real

noncomputable section

/-- Unit and reference convention for the dry-volume and volume-fraction data. -/
def volumeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "V0, V, φ"
    unit := "m^3, m^3, dimensionless"
    reference := "dry reference volume V0 with additive-volume swelling" }

/-- Unit convention for the solvent molar volume. -/
def molarVolumeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "V1bar"
    unit := "m^3 mol^-1"
    reference := "pure solvent reference state" }

/-- Unit convention for the effective network-chain amount per dry volume. -/
def chainDensityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "nu_e"
    unit := "mol m^-3"
    reference := "dry reference volume V0" }

/-- Unit convention for free energies. -/
def freeEnergyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ΔF_mix, ΔF_el, ΔF"
    unit := "J"
    reference := "dry-reference affine Gaussian network at fixed T and p" }

/-- Data of a neutral gel described by the dry-reference Flory–Rehner model.

`constants` supplies Avogadro's constant `NA` and Boltzmann's constant `kB`
through the shared kernel interface; `V0` is the dry reference volume, `V1bar`
the solvent molar volume, `nu_e` the effective network-chain amount per dry
volume, `chi` the interaction parameter, and `T`, `p` the temperature and
pressure held fixed during the solvent exchange. -/
structure Model where
  constants : ChemLean.Kernel.PhysicalConstants
  V0 : ℝ
  V1bar : ℝ
  nu_e : ℝ
  chi : ℝ
  T : ℝ
  p : ℝ
  V0_pos : 0 < V0
  V1bar_pos : 0 < V1bar
  nu_e_pos : 0 < nu_e
  T_pos : 0 < T
  convention : ChemLean.Kernel.QuantityConvention := volumeConvention

/-- Coefficient `NA * V0 / V1bar` converting `φ⁻¹ - 1` into the solvent
molecule number `N1`. -/
def chainCoefficient (M : Model) : ℝ := M.constants.NA * M.V0 / M.V1bar

/-- Thermal energy `kB * T` in joule. -/
def thermalEnergy (M : Model) : ℝ := M.constants.kB * M.T

/-- Swollen volume `V = V0 / φ`, in cubic metre. -/
def swollenVolume (M : Model) (φ : ℝ) : ℝ := M.V0 / φ

/-- Solvent molecule number `N1 = (NA * V0 / V1bar) * (φ⁻¹ - 1)` of the
additive-volume isotropic state. -/
def solventMoleculeNumber (M : Model) (φ : ℝ) : ℝ :=
  chainCoefficient M * (φ⁻¹ - 1)

/-- Isotropic principal stretch `α = φ^(-1/3)`. -/
def isotropicStretch (φ : ℝ) : ℝ := φ ^ (-(1 : ℝ) / 3)

/-- Mixing free energy `ΔF_mix = N1 * k_B * T * (ln(1 - φ) + χ φ)`, in joule. -/
def mixingFreeEnergy (N1 kBT φ χ : ℝ) : ℝ :=
  kBT * N1 * (Real.log (1 - φ) + χ * φ)

/-- Elastic free energy of an affine Gaussian network,
`ΔF_el = (NA * nu_e * V0 * k_B * T / 2) *
  (α_x^2 + α_y^2 + α_z^2 - 3 - ln(α_x α_y α_z))`, in joule. -/
def elasticFreeEnergy (NA nu_e V0 kBT αx αy αz : ℝ) : ℝ :=
  (NA * nu_e * V0 * kBT / 2) *
    (αx ^ 2 + αy ^ 2 + αz ^ 2 - 3 - Real.log (αx * αy * αz))

/-- Isotropic mixing free energy, with `N1` and `φ` tied by additive volumes. -/
def isotropicMixingFreeEnergy (M : Model) (φ : ℝ) : ℝ :=
  mixingFreeEnergy (solventMoleculeNumber M φ) (thermalEnergy M) φ M.chi

/-- Isotropic elastic free energy after substituting `α_x = α_y = α_z = φ^(-1/3)`.
The displayed form uses `α^2 = φ^(-2/3)` and `ln(α^3) = -ln φ`. -/
def isotropicElasticFreeEnergy (M : Model) (φ : ℝ) : ℝ :=
  (M.constants.NA * M.nu_e * M.V0 * thermalEnergy M / 2) *
    (3 * φ ^ (-(2 : ℝ) / 3) - 3 + Real.log φ)

/-- Total model free energy `ΔF_mix + ΔF_el` along the isotropic branch. -/
def totalFreeEnergy (M : Model) (φ : ℝ) : ℝ :=
  isotropicMixingFreeEnergy M φ + isotropicElasticFreeEnergy M φ

/-- The Flory–Rehner scalar residual
`ln(1-φ) + φ + χ φ^2 + nu_e V1bar (φ^(1/3) - φ/2)`. -/
def frResidual (M : Model) (φ : ℝ) : ℝ :=
  Real.log (1 - φ) + φ + M.chi * φ ^ 2 +
    M.nu_e * M.V1bar * (φ ^ ((1 : ℝ) / 3) - φ / 2)

/-- Volume fraction implied by a solvent molecule number through the
additive-volume relation: `φ = C / (C + N1)` with
`C = NA * V0 / V1bar`. -/
def phiOfMolecules (M : Model) (N1 : ℝ) : ℝ :=
  chainCoefficient M * (chainCoefficient M + N1)⁻¹

/-- Solvent equilibrium condition at fixed `T` and `p`: the derivative of the
total model free energy with respect to the solvent molecule number `N1`
vanishes. -/
def IsSolventEquilibrium (M : Model) (N1 : ℝ) : Prop :=
  HasDerivAt (fun n : ℝ => totalFreeEnergy M (phiOfMolecules M n)) 0 N1

end

end FRSWELL
