import Definitions
import Statements
import Proofs

/-!
# Relation artifact: Landau–Zener (TH-000008) ↔ Slater–Condon (TH-000061)

Candidate space: a two-determinant reduction of the Slater–Condon matrix-element
calculus, bridged to the Landau–Zener constant coupling `V` by
`ChemRelation.Bridge`.  Main declaration: `ChemRelation.Result`, proved by
`ChemRelation.result_holds`.  The result records that the bridge fixes only the
coupling; the sweep slope and `ℏ` remain independent, so the Landau–Zener
prediction is not determined by the Slater–Condon data.
-/
