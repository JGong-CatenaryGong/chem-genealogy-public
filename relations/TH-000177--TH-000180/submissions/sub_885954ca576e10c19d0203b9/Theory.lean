/-
Entry module for the MBD ↔ REGSOL relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000177 v1 (MBD).
* `Proofs/RightInterface.lean` — read-only copy of TH-000180 v1 (REGSOL).
* `Definitions.lean` — bridge vocabulary: the shared-constant premise, the
  molar ↔ molecular dictionary, and the two energy functions `kineticEnergy`
  and `molecularInteractionEnergy`.
* `Statements.lean` — the individual energy-balance lemmas, the coincidence, the
  compatibility boundary and concrete witnesses.
* `Proofs.lean` — assembles `ChemRelation.Result`.
-/
import Proofs
import Statements