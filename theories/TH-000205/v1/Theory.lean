import Definitions
import Statements
import Proofs

/-!
# Linearized Poisson–Boltzmann Equation and Debye Screening (TH-000205)

This artifact formalizes the weak-potential mean-field linearization of the
Poisson–Boltzmann equation for an electrolyte with constant permittivity
`ε > 0`, positive temperature `T > 0`, bulk number densities `n_i∞ > 0`,
signed charge numbers `z_i`, and bulk electroneutrality
`∑_i z_i n_i∞ = 0`:

* `LPB.linearizedSource_eq_kappaSq_mul`: first-order expansion of the ionic
  charge density, using bulk electroneutrality, gives the Helmholtz source
  `κ² ψ` with `κ² = e² (ε k_B T)⁻¹ ∑_i n_i∞ z_i²`.
* `LPB.nonlinearSource_eq_kappaSq_mul_add_remainder` and
  `LPB.abs_linearizationRemainder_le`: the nonlinear source equals `κ² ψ` plus
  the exponential Taylor remainder, bounded quadratically in the
  weak-potential regime `|z_i e ψ / (k_B T)| ≤ 1`.
* `LPB.kappaSq_pos_of_charged`, `LPB.debyeLength_pos_of_charged`,
  `LPB.kappa_mul_debyeLength`: `κ² > 0`, `λ_D = κ⁻¹ > 0`, and `κ λ_D = 1`
  when some species carries nonzero charge.
* `LPB.planar_solution_satisfies_helmholtz`,
  `LPB.planar_solution_boundary`, `LPB.planar_solution_tendsto_zero`,
  `LPB.planar_decay_solution_unique`: the planar boundary-value solution
  `ψ(x) = ψ0 exp(-κ x)` solves `ψ'' = κ² ψ`, satisfies `ψ(0) = ψ0`, decays at
  `+∞`, and is the unique decaying solution.
* `LPB.yukawa_radial_helmholtz`, `LPB.yukawa_tendsto_zero`,
  `LPB.screenedCoulomb_tendsto_coulomb`, `LPB.yukawaPotential_eq_card_form`:
  the radial screened Coulomb potential `q exp(-κ r)/(4π ε r)` solves the
  radial Helmholtz equation off the origin, decays at infinity, and reduces
  to the Coulomb potential as `κ → 0`.
* `LPB.lpb_main_theorem`: bundled statement of these results.

The formalization is restricted to weak-potential mean-field screening with
constant permittivity; ion-size, correlation, dielectric-saturation, nonlinear
high-potential effects, and the separate Debye–Hückel activity-coefficient
limiting law are outside its scope.
-/
