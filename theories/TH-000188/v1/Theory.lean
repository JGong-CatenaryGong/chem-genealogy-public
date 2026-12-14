import Statements
import Proofs

/-!
# Cottrell Potential-Step Diffusion Current (TH-000188)

This artifact formalizes the ideal planar semi-infinite diffusion-limited
potential-step model of the Cottrell equation.  The error function is defined by
the card's integral formula, the similarity profile
`c(x,t) = c_b erf(x / (2 √(D t)))` is defined on `x ≥ 0`, `t ≥ 0`, and the
Faraday constant `F` is imported from `ChemLean.Kernel.PhysicalConstants`.

Main results:

* `COTTRELL.profile_heat_equation` : the similarity profile satisfies
  `∂_t c = D ∂_xx c` for `t > 0`.
* `COTTRELL.surface_gradient_formula` : `(∂c/∂x)_{x=0} = c_b / √(π D t)`.
* `COTTRELL.current_formula` : `i(t) = n F A c_b √(D / (π t))`.
* `COTTRELL.current_mul_sqrt_time` : `i(t) √t = n F A c_b √(D / π)`.
* `COTTRELL.charge_formula` : `Q(t) = 2 n F A c_b √(D t / π)`.
* `COTTRELL.cottrell_equation` : the bundled statement of the card.

The profile also realizes the surface, initial and far-field conditions
(`profile_surface_zero`, `profile_initial`, `profile_tendsto_atTop`).  The
model deliberately excludes finite electrode kinetics, migration, convection,
double-layer charging, finite-cell boundaries and the nonphysical short-time
divergence, matching the card's non-claims.
-/
