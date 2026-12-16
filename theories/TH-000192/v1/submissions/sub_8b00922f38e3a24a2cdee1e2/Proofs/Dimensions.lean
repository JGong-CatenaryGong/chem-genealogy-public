/-
# Stokes–Einstein mobility relation: dimensional checks

The SI dimensions of the quantities in the Stokes–Einstein chain are recorded
with the shared kernel type `ChemLean.Kernel.Dimension`.  The identities below
check, by kernel computation (`decide`), that

* dynamic viscosity `η` has dimension `M L⁻¹ T⁻¹` (`Pa s`);
* the Stokes coefficient `ζ = 6 π η a` has dimension `M T⁻¹` (`kg s⁻¹`);
* mobility `μ_mob = ζ⁻¹` has dimension `M⁻¹ T` (`s kg⁻¹`);
* `k_B T μ_mob` has dimension `L² T⁻¹` (`m² s⁻¹`);
* `6 D t` has dimension `L²` (`m²`).
-/
import Definitions
import Mathlib.Tactic

namespace ChemLean.STOKESE

open ChemLean.Kernel

/-! ### Explicit component forms -/

theorem viscosityDimension_eq :
    viscosityDimension = { L := -1, M := 1, T := -1 } := by decide

theorem dragCoefficientDimension_eq :
    dragCoefficientDimension = { L := 0, M := 1, T := -1 } := by decide

theorem mobilityDimension_eq :
    mobilityDimension = { L := 0, M := -1, T := 1 } := by decide

theorem diffusivityDimension_eq :
    diffusivityDimension = { L := 2, M := 0, T := -1 } := by decide

/-! ### Dimensional bookkeeping of the Stokes–Einstein chain -/

theorem dragCoefficientDimension_add_velocity :
    dragCoefficientDimension + Dimension.velocity = Dimension.force := by decide

theorem mobilityDimension_eq_neg_dragCoefficientDimension :
    mobilityDimension = -dragCoefficientDimension := by decide

theorem energyDimension_add_mobilityDimension :
    Dimension.energy + mobilityDimension = diffusivityDimension := by decide

theorem diffusivityDimension_add_time :
    diffusivityDimension + Dimension.time = Dimension.area := by decide

/-! ### Unit scale checks (`SIUnit` conversion factors to coherent SI) -/

theorem pascalSecond_toSI : pascalSecond.toSI = 1 := rfl

theorem secondPerKilogram_toSI : secondPerKilogram.toSI = 1 := rfl

theorem squareMeterPerSecond_toSI : squareMeterPerSecond.toSI = 1 := rfl

end ChemLean.STOKESE