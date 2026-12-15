import Definitions
import Statements
import Proofs

/-!
# Nernst–Planck Electrodiffusion and Current Conservation (TH-000201)

This artifact formalizes the ideal dilute electrostatic Nernst–Planck flux law
for ionic species in three spatial coordinates,
`J_i = -D_i ∇c_i - (D_i z_i F/(R T)) c_i ∇φ`, together with the species balance
`∂_t c_i + ∇·J_i = R_i`, the electric current density `i = F ∑_i z_i J_i`, the
resulting local charge-current conservation law, the zero-flux differential
condition `∇[ln c_i + z_i F φ/(R T)] = 0` and the recovered Boltzmann profile
`c_i(x) = c_{i,∞} exp[-z_i F (φ(x)-φ_∞)/(R T)]`, and the integral total-amount
conservation laws for a box and for an explicit smooth-domain interface.

Main declarations:

* `NPFLUX.charge_current_conservation`: local charge-current balance including
  production.
* `NPFLUX.charge_conservation_no_production`: source-free local conservation
  `∂_t ρ + ∇·i = 0`.
* `NPFLUX.zero_flux_log_potential_gradient`: zero flux implies vanishing
  gradient of `ln c_i + z_i F φ/(R T)`.
* `NPFLUX.boltzmann_profile_of_zero_flux`: zero flux and positive concentration
  imply the Boltzmann concentration profile on `ℝ³`.
* `NPFLUX.box_balance_law`, `NPFLUX.box_balance_law_conserved`,
  `NPFLUX.box_total_amount_conserved`: box integral balance and conservation
  of each species' total amount with no production and zero boundary flux.
* `NPFLUX.smooth_domain_balance_law`,
  `NPFLUX.smooth_domain_balance_law_conserved`,
  `NPFLUX.smooth_domain_total_amount_conserved`: the corresponding conditional
  balance laws for a smooth bounded domain.

The formalization is restricted to the card's dilute ideal, constant-diffusivity,
electrostatic scalar-potential model without bulk advection; concentrated
solutions, convection, time-dependent vector potentials, and association
equilibria are outside its scope.
-/
