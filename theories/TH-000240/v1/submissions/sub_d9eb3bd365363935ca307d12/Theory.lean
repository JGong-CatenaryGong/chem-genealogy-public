import Definitions
import Statements
import Proofs

/-!
# Two-Site Frenkel Exciton Bright and Dark State Selection (TH-000240)

This artifact formalizes the pure two-site Frenkel-exciton model with real
onsite energy `E` and coupling `J`. The Hamiltonian is
`H = [[E, J], [J, E]]` acting on two-component site amplitudes, with eigenstates
`|±⟩ = (|1⟩ ± |2⟩)/√2`, eigenvalues `E_± = E ± J`, and transition dipoles
`μ_± = (μ_1 ± μ_2)/√2`.

Main declarations:

* `FRENKEL2.eigenstate_equations`: `H |±⟩ = (E ± J)|±⟩` for `H = [[E, J], [J, E]]`.
* `FRENKEL2.parallel_selection_rules`: for `μ_1 = μ_2 = μ`, the `+` state has
  `|μ_+|^2 = 2|μ|^2` and the `-` state is dark (`|μ_-|^2 = 0`).
* `FRENKEL2.antiparallel_selection_rules`: for `μ_1 = -μ_2 = μ`, these rules
  reverse: the `+` state is dark and `|μ_-|^2 = 2|μ|^2`.
* `FRENKEL2.parallel_radiative_rates` and
  `FRENKEL2.antiparallel_radiative_rates`: with `k_rad = κ|μ|^2`, the bright
  channel has twice the monomer rate and the dark channel vanishes.
* `FRENKEL2.bright_dark_selection`: bundled primary theorem combining the
  eigenstate equations, both dipole-selection orientations, and both
  radiative-rate laws.

The formalization is restricted to the card's fixed-geometry pure two-site
Frenkel model; vibronic coupling, charge-transfer mixing, disorder, and excimer
relaxation are outside its scope.
-/
