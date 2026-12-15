import Proofs.LeftInterface
import Proofs.RightInterface
import Definitions
import Statements

/-!
  Proof summary for the conditional composition between TH-000053
  (Hartree–Fock SCF theory) and TH-000079 (Hückel chain/ring spectra).

  All relation proofs are in `Statements.lean` and rely on the explicit bridge
  `ChemRelation.ChainHFBridge` (B1).  The left and right accepted interfaces are
  copied verbatim into `Proofs/LeftInterface.lean` and
  `Proofs/RightInterface.lean`; no local declarations from either theory are
  redefined here.
-/
