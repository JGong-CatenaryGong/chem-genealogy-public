import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fluorescence anisotropy and the Perrin relation

Definitions for the Perrin rotational-diffusion relation: the anisotropy
`r = (I∥ − I⊥)/(I∥ + 2I⊥)`, the fundamental anisotropy `r₀ = (3cos²β − 1)/5`,
the single-exponential rotational correlation `r(t) = r₀ exp(−t/θ)`, the
fluorescence decay `I(t) = I₀ exp(−t/τ)` and the intensity-weighted
steady-state anisotropy.

Units are recorded through the kernel `SIUnit` interface (seconds for the
lifetimes `τ`, `θ`).
-/

open MeasureTheory

namespace ANISO

/-- Steady-state anisotropy from parallel and perpendicular intensities. -/
noncomputable def anisotropy (Ipar Iperp : ℝ) : ℝ :=
  (Ipar - Iperp) / (Ipar + 2 * Iperp)

/-- Fundamental anisotropy for a fixed angle `β` between absorption and
emission dipoles. -/
noncomputable def r0 (beta : ℝ) : ℝ :=
  (3 * Real.cos beta ^ 2 - 1) / 5

/-- Single-exponential rotational correlation `r(t) = r₀ exp(−t/θ)` of an
isotropically diffusing spherical rotor. -/
noncomputable def rOfTime (r0 theta t : ℝ) : ℝ :=
  r0 * Real.exp (-(t / theta))

/-- Total single-exponential fluorescence `I(t) = I₀ exp(−t/τ)`. -/
noncomputable def fluorescence (I0 tau t : ℝ) : ℝ :=
  I0 * Real.exp (-(t / tau))

/-- Intensity-weighted steady-state anisotropy
`r̄ = ∫₀^∞ I(t) r(t) dt / ∫₀^∞ I(t) dt`. -/
noncomputable def steadyAnisotropy (I0 tau r0 theta : ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t * rOfTime r0 theta t) /
    (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t)

/-- The rotational correlation time `θ` read in seconds through the kernel
`SIUnit.second`. -/
noncomputable def thetaInSeconds (theta : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.second
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.second theta)

/-- The fluorescence lifetime `τ` read in seconds through the kernel
`SIUnit.second`. -/
noncomputable def tauInSeconds (tau : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.second
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.second tau)

end ANISO
