/-
ChemLean relation package — entry module.

Task job_beaefcb450f582b0e9bf5de2: an `explore_relation` artifact relating

* LEFT  TH-000008 `LZ`  — Landau–Zener transition;
* RIGHT TH-000156 `CCR` — canonical commutation relation and Heisenberg uncertainty.

Layout (fixed by discipline v2):
* `Proofs/LeftInterface.lean`  — verbatim left interface copy (namespace `LZ`);
* `Proofs/RightInterface.lean` — verbatim right interface copy (namespace `CCR`);
* `Definitions.lean` — candidate space, symbol mapping, bridge premises, and the
  definitional identity `shared_hbar`;
* `Statements.lean`  — `ChemRelation.Result`, the separation lemma, concrete
  witnesses, and proofs;
* `Proofs.lean`      — projections and audit facts.

The relation is a `conditionalComposition` at the shared kernel-calibrated
reduced Planck constant; it is explicitly **not** a physical implication between
the Landau–Zener asymptotic law and the Heisenberg inequality, and the separation
lemma witnesses that the two endpoints are not observationally equivalent.
-/
import Definitions
import Statements
import Proofs

/-!
## Endpoint declarations used

Left (`LZ`, TH-000008 v3):
`LZ.LandauZenerModel`, `LZ.LandauZenerModel.exponent`,
`LZ.LandauZenerModel.diabaticSurvival`, `LZ.hbarOf`, `LZ.exponent_eq_h_convention`,
`LZ.landauZener_transition`, `LZ.hbarModel`, `LZ.unitConstants`.

Right (`CCR`, TH-000156 v1):
`CCR.hbar`, `CCR.hbar_val`, `CCR.hbar_pos`,
`CCR.heisenberg_uncertainty_principle`, `CCR.uncertainty_bound_is_sharp`.

## Main declaration

`ChemRelation.Result` (see `Statements.lean`).
-/
