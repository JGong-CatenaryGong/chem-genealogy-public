import Definitions
import Statements
import Proofs

/-!
# RRKM Microcanonical Unimolecular Rate and Threshold (TH-000265)

This artifact formalizes the single-channel, fixed-energy RRKM statistical model
for one fixed conserved-symmetry sector.

Main objects:

* `RRKM.Channel`: Planck's constant (through the kernel `PhysicalConstants`
  record), the zero-point-corrected threshold `E0`, the finite family of
  orthogonal-mode transition-state energies `ε_j^‡` excluding the reaction
  coordinate, the reactant density of active states `ρ`, and a label for the
  fixed conserved-symmetry sector.
* `RRKM.tsSum`: the transition-state sum of states
  `N^‡(ε) = ∑_j Θ(ε - ε_j^‡)`, with `Θ(x) = 1` for `x ≥ 0` and `0` otherwise.
  Path degeneracy is included by repeating energies, and `RRKM.Channel.pathLift`
  makes the duplication operation explicit.
* `RRKM.rate`: `k(E) = 0` for `E < E0` and
  `k(E) = N^‡(E - E0) / (h * ρ(E))` for `E > E0`.

Main results:

* `RRKM.rrkm_rate_law`: the RRKM rate law for `E < E0` and for `E > E0` with
  `ρ(E) > 0`, together with the positivity equivalence
  `0 < k(E) ↔ 0 < N^‡(E - E0)` and uniqueness of the rate as the solution of
  `r * h * ρ(E) = N^‡(E - E0)`.
* `RRKM.tsSum_mono`, `RRKM.tsSum_eq_zero_iff`, `RRKM.tsSum_eq_card_of_ge`,
  `RRKM.tsSum_pathLift`: monotonicity, the zero set, saturation at the level
  count, and path-degeneracy scaling of the transition-state sum of states.

The model assumes rapid intramolecular energy randomization, a microcanonical
reactant population, and unit transmission through a fixed dividing surface
without recrossing.  It does not include tunnelling, non-RRKM dynamics,
collisional activation, pressure-dependent master-equation relaxation, or
thermal averaging, exactly as stated by the Theory Card.
-/
