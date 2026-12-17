/-
# Pair-Potential Second Virial Coefficient and Hard-Sphere Excluded Volume

**Theory `TH-000207` (`B2PAIR`).**  For a classical dilute gas of identical
particles with isotropic pair potential `u(r)`, the molar second virial
coefficient is

`B_2(T) = -2π N_A ∫_0^∞ [e^{-u(r)/(k_B T)} - 1] r^2 dr`

provided the integral converges.  For hard spheres of diameter `σ`, the
Boltzmann weight is `0` inside the core `r < σ` and `1` outside, giving the
exact excluded-volume coefficient

`B_2 = 2π N_A ∫_0^σ r^2 dr = 2π N_A σ^3 / 3`

independent of temperature.  A Boyle temperature `T_B`, when present, satisfies
`B_2(T_B) = 0` and separates the negative and positive sign regions; this is
proved abstractly for strictly increasing coefficients and concretely for the
square-well model, where

`T_B = ε / [k_B log(λ^3/(λ^3 - 1))]`.

The artifact also records the sign criteria for repulsive and attractive
potentials, monotonicity of `B_2` with respect to the potential, and uniqueness
of the leading `1/V_m` coefficient in the virial expansion
`p V_m/(R T) = 1 + B_2/V_m + O(V_m^{-2})`.

Primary declaration: `ChemLean.B2PAIR.hardSphereSecondVirialCoefficient_eq`.
-/
import Statements

namespace ChemLean.B2PAIR

open MeasureTheory Set
open ChemLean.Kernel

noncomputable section

/-- **Assembled hard-sphere second-virial theorem.**  At every temperature
`T > 0`, hard spheres of diameter `σ > 0` have molar second virial coefficient
`2π N_A σ^3 / 3`; the value is independent of `T` and strictly positive. -/
theorem main (C : PhysicalConstants) {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    hardSphereSecondVirialCoefficient C T σ = 2 * Real.pi * C.NA * σ ^ 3 / 3 ∧
      (∀ T' : ℝ, 0 < T' →
        hardSphereSecondVirialCoefficient C T' σ = 2 * Real.pi * C.NA * σ ^ 3 / 3) ∧
      0 < hardSphereSecondVirialCoefficient C T σ := by
  have hmain := hardSphereSecondVirialCoefficient_eq C (T := T) (σ := σ) hT hσ
  refine ⟨hmain, ?_, ?_⟩
  · intro T' hT'
    exact hardSphereSecondVirialCoefficient_eq C (T := T') (σ := σ) hT' hσ
  · rw [hmain]
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity

end

end ChemLean.B2PAIR
