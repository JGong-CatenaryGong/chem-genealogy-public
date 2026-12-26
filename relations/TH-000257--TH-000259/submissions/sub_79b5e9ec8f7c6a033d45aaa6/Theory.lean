/-
Entry module for the RDM2 ↔ PDEN2 relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000257 v1 (RDM2).
* `Proofs/RightInterface.lean` — read-only copy of TH-000259 v1 (PDEN2).
* `Definitions.lean` — bridge vocabulary: the decoding dictionary `decode`,
  `tailMeasure`, the shared model class `SharedModel` and the unit convention.
* `Statements.lean` — object alignment, normalization and antisymmetry bridge
  lemmas, two-way transfer of the trace-normalization theorem, Pauli-hole and
  Hermiticity transfers, compatibility boundary points, the assembled
  `ChemRelation.Result`, and concrete nonempty witnesses.
* `Proofs.lean` — assembles the package.
-/
import Proofs
import Statements
import Definitions
