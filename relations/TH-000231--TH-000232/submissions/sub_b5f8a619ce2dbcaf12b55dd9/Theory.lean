/-
  ChemLean relation entry module.

  Task: explore the formal relation between

  * TH-000231, Measurement-Corrected Operational Definition of
    Aggregation-Induced Emission (left, namespace `AIEOBS`), version 1,
    submission `sub_23acdcba703224aaa40d37ef`; and
  * TH-000232, Photon-Counting Quantum Yield of a Single Prompt Emitting
    State (right, namespace `PHOTONQY`), version 1, submission
    `sub_f0e9b14af6e063dd9a1c63b4`.

  Relation: `conditionalComposition` (proved).

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (`theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — bridge data: the right theory's prompt state
    `ChemRelation.PromptState`, the bridge B1 `ChemRelation.RateRealization`
    identifying the left corrected yield with the right photon-counting yield,
    and its transport along equal yields;
  * `Proofs.lean` — proved bridge lemmas (yield transfer, premise consequence
    `Φ < 1 ↔ knr > 0`, calibrated criterion composition, matched-total-rate
    corollaries, and the uncalibrated-inflation invisibility boundary);
  * `Statements.lean` — main declaration `ChemRelation.Result`, compatibility
    boundary lemmas and the concrete non-empty witness;
  * `Proofs/Audit.lean` — `#print axioms` audit;
  * `Theory.lean` — this entry module.

  Main declaration: `ChemRelation.Result`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Definitions
import Proofs
import Statements
import Proofs.Audit

namespace ChemRelation

end ChemRelation
