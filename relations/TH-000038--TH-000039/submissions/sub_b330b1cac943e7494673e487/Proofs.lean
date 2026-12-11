/-
ChemLean relation package — Proofs layer.

All substantive proofs live in `Statements.lean` (the main declaration
`ChemRelation.Result`, the conditional composition, the physical
distinguishability theorem, and the concrete witness).  This module re-exports
them so that the package follows the required Theory/Definitions/Statements/
Proofs layout without duplicating proof terms.
-/
import Statements

namespace ChemRelation

end ChemRelation
