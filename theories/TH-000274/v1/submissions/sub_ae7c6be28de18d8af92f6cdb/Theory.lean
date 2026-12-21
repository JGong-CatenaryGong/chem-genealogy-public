import Definitions
import Statements
import Proofs

/-!
# Flory–Rehner isotropic gel-swelling equilibrium (TH-000274)

This artifact formalizes the dry-reference, affine Gaussian-network
Flory–Rehner equilibrium condition for a neutral isotropic gel.

Main objects:

* `FRSWELL.Model`: dry reference volume `V0`, solvent molar volume `V1bar`,
  effective network-chain amount per dry volume `nu_e > 0`, interaction
  parameter `chi`, temperature `T > 0`, pressure `p`, and a kernel
  `PhysicalConstants` record supplying `NA > 0` and `kB > 0`.
* `FRSWELL.solventMoleculeNumber`: `N1 = (NA * V0 / V1bar) * (φ⁻¹ - 1)`.
* `FRSWELL.mixingFreeEnergy`: `ΔF_mix = N1 kB T (ln(1 - φ) + χ φ)`.
* `FRSWELL.elasticFreeEnergy` and `FRSWELL.isotropicElasticFreeEnergy`:
  the affine Gaussian-network elastic free energy and its isotropic
  `α_i = φ^(-1/3)` specialization.
* `FRSWELL.IsSolventEquilibrium`: the derivative condition
  `∂(ΔF_mix + ΔF_el)/∂N1 = 0` at fixed `T` and `p`.

Main results:

* `FRSWELL.isotropicElasticFreeEnergy_eq_general`: the simplified isotropic
  elastic expression equals the card's general `α_x, α_y, α_z` expression at
  `α_i = φ^(-1/3)`.
* `FRSWELL.hasDerivAt_totalFreeEnergy`: differentiation with respect to `φ`
  gives `-(C kB T φ⁻²) * frResidual`.
* `FRSWELL.hasDerivAt_totalFreeEnergy_of_molecules`: by the chain rule,
  differentiation with respect to `N1` gives `kB T * frResidual`.
* `FRSWELL.equilibrium_implies_frEquation`: the main theorem,
  `ln(1 - φ) + φ + χ φ² + ν_e V1bar (φ^(1/3) - φ/2) = 0` for every interior
  equilibrium state `0 < φ < 1`.

The artifact does not assert uniqueness or global stability of a root.  The
ionic osmotic pressure, finite chain extensibility, network defects, and
composition-dependent `χ` are outside the model, as stated by the Theory Card.
-/
