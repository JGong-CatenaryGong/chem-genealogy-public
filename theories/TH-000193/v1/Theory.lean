import Definitions
import Statements
import Proofs

/-!
# Quantum Probability Current and Continuity Equation (TH-000193)

This artifact formalizes the local continuity law for the probability density
and current of a spinless non-relativistic Schrödinger particle in three
dimensions, together with its integral and box/smooth-domain consequences.

Main declarations:

* `QPC.continuity_equation`: pointwise local balance
  `∂_t ρ + ∇·j = 0` derived from the Schrödinger equation with a real scalar
  potential and the current `j = (ℏ/m) Im(Ψ* ∇Ψ)`.
* `QPC.density_hasDerivAt_neg_divergence`: the same local balance in
  `HasDerivAt` form.
* `QPC.box_balance_law`: for a bounded axis-aligned box, the time derivative of
  the enclosed probability equals minus the outward boundary flux, using
  Mathlib's box divergence theorem and differentiation under the integral.
* `QPC.box_balance_law_conserved`: vanishing boundary flux implies zero time
  derivative of enclosed probability.
* `QPC.smooth_domain_balance_law`: the corresponding balance law for a smooth
  bounded region, conditional on an explicit `SmoothDomain` divergence-theorem
  interface (instantiated for boxes by `QPC.boxDomain`).
* `QPC.quantum_probability_continuity`: the bundled main theorem.

The formalization is restricted to the card's spinless real-potential model;
electromagnetic vector potentials, spin-dependent currents, relativistic wave
equations, and absorbing complex potentials are outside its scope.
-/
