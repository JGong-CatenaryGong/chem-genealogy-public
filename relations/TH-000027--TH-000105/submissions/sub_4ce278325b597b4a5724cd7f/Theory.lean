/-
  ChemRelation — root module for the relation between TH-000027 FluorPhos and
  TH-000105 FANO.

  Layers:
  * `Proofs/LeftInterface`  — verbatim interface copy of the accepted
    FluorPhos formalization (theory_no TH-000027, version 3).
  * `Proofs/RightInterface` — verbatim interface copy of the accepted Fano
    formalization (theory_no TH-000105, version 3).
  * `Definitions` — the decoded level scheme `fanoRates` and the explicit
    bridge record `FanoRateBridge`.
  * `Proofs` — the algebraic identity `profile_eq_yieldRatio`, the non-yield
    boundary lemmas, the non-uniqueness witness, and the range coincidence.
  * `Statements` — `ResultStatement`, the primary theorem `Result`, the
    concrete witness, and the compatibility boundaries.

  The relation is a `mathematicalCoincidence`: the Fano profile is exactly
  `D²` times the left yield ratio for a rate assignment read off from `(q, ε)`.
  It is not a physical model equivalence and does not assert that a Fano
  lineshape is a quantum yield.
-/
import Definitions
import Proofs
import Statements
