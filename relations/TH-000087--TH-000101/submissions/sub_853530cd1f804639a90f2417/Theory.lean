/-
Entry module for the FCPOIS ↔ KKR relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000087 v3 (FCPOIS).
* `Proofs/RightInterface.lean` — read-only copy of TH-000101 v3 (KKR).
* `Definitions.lean` — bridge vocabulary: the two Kramers–Kronig kernels, the
  vibronic band `band a N Ωg ω γ` with weights `a`, the Poisson band
  `poissonBand S N Ωg ω γ`, and the explicit bridge premise
  `SymmetricLorentzKKR`.
* `Statements.lean` — individual relation statements and concrete witnesses.
* `Proofs.lean` — assembled `ChemRelation.Result`.
-/
import Definitions
import Statements
import Proofs
