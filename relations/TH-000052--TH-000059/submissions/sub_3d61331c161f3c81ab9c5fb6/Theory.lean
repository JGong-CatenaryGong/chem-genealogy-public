/-
  ChemLean relation entry module.

  Task: explore the formal relation between

  * TH-000052, Slater Determinant (left, namespace `SD`), version 3,
    submission `sub_3f6f66142ce99d9c568fea72`; and
  * TH-000059, Closed-Shell Density-Matrix Formalism (right, namespace
    `CSDM`), version 3, submission `sub_5238bb2907afb2fc0405e887`.

  Relation: `conditionalComposition` (proved).

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (`theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — bridge data: the LCAO symbol mapping `lcaoOrbital`,
    the Gram matrix `orbitalGram`, bridge premise B1 `OrbitalsOrthonormal`,
    the left-shaped premise B2 `IntegralOverlapDelta`, and the concrete
    witness conventions;
  * `Proofs.lean` — proved bridge lemmas (integral/overlap reduction,
    B1 ↔ B2 equivalence, premise transport G1 → A5, density decomposition
    `ρ = 2∑|φ_i|²`, and the composition with the right main theorem);
  * `Statements.lean` — main declaration `ChemRelation.Result`, the
    compatibility-boundary lemmas, the Pauli-blindness boundary, and the
    concrete non-empty witnesses;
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
