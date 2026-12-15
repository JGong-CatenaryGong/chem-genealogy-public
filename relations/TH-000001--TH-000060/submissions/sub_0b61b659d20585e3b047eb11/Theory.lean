/-
Entry module for the BO ↔ ERI-symmetry relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000001 v3 (BO approximation).
* `Proofs/RightInterface.lean` — read-only copy of TH-000060 v3 (eightfold ERI symmetry).
* `Definitions.lean` — bridge premises BP-1 … BP-5, concrete models, group-action permutation.
* `Statements.lean`  — the individual relation statements S1 … S15 with proofs.
* `Proofs.lean`      — the assembled main declaration `ChemRelation.Result`.
-/
import Definitions
import Statements
import Proofs

#print axioms ChemRelation.Result
#print axioms ChemRelation.no_identification
#print axioms ChemRelation.domain_invariant_of_eri
#print axioms ChemRelation.eriModel_gap
#print axioms ChemRelation.identification_trivial_case
#print axioms ChemRelation.nonvacuous_witness
