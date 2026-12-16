/-
Entry module for the Slater–Condon ↔ hydrogenic-spectrum relation package
(`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean` — read-only copy of TH-000061 v3
  (Slater–Condon Rules);
* `Proofs/RightInterface.lean` — read-only copy of TH-000174 v1
  (hydrogenic Coulomb spectrum and radial wavefunctions);
* `Definitions.lean` — the bridge vocabulary: `ShellIndex`, `shellH`,
  `shellW`, `HydrogenicShellEmbedding`, `canonicalEmbedding`, `singletonDet`;
* `Statements.lean` — the relation statements, the two-electron boundary and
  the concrete witness, assembled into `ChemRelation.Result`;
* `Proofs.lean` — non-vacuity and `#print axioms` audit.

The established relation is a conditional composition on the one-electron
single-determinant sector, with explicit bridge hypotheses recorded in
`report.json`.
-/
import Proofs