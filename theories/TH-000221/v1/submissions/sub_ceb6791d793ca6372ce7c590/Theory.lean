import Definitions
import Statements
import Proofs

/-!
# Exact Factorization of the Electron–Nuclear Wavefunction (TH-000221)

This artifact formalizes the exact factorization of a square-integrable
electron–nuclear wavefunction at every non-nodal nuclear configuration.

The electronic degrees of freedom at a fixed nuclear configuration and time
are represented by a vector `Ψ` in a complex normed space `E` (physically the
electronic `L²` space), and the squared electronic norm is the nuclear marginal
density `‖Ψ‖² = ∫ |Ψ(x,Q,t)|² dx`.  For a reduced Planck constant `ħ` and a
real phase `S`, the artifact defines

* the nuclear marginal amplitude `χ = e^{iS/ħ} [∫|Ψ|²dx]^{1/2}`
  (`EXF.nuclearAmplitude`),
* the conditional electronic amplitude `Φ = Ψ / χ`
  (`EXF.conditionalAmplitude`),

and proves the central results:

* exact reconstruction `Ψ = χ Φ`, partial normalization `‖Φ‖ = 1`, and the
  marginal identity `‖χ‖² = ∫ |Ψ|²` (`EXF.exact_factorization`,
  `EXF.exact_factorization_at`);
* gauge invariance under `χ ↦ e^{-iθ/ħ} χ` and `Φ ↦ e^{iθ/ħ} Φ`
  (`EXF.gauge_invariance`, `EXF.gauge_invariance_phase_at`);
* uniqueness of the pair up to a nuclear phase
  (`EXF.factorization_unique_up_to_phase`,
  `EXF.factorization_unique_family`);
* exclusion of nodal configurations at which the marginal vanishes
  (`EXF.nodal_obstruction`, `EXF.nodal_no_normalized_conditional`);
* nontrivial phase dependence, showing that the product statement alone does
  not choose a phase (`EXF.phase_ambiguity`).

The formalization does not choose a phase, does not solve the coupled marginal
and conditional equations, and does not assert a single Born–Oppenheimer
product approximation.
-/
