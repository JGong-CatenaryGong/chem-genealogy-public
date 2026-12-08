/-
  Proofs/CommonInterface.lean — both interface copies in ONE module.

  Declarations of `LeftInterface` (verbatim `RACI`, TH-000010 v3) are re-stated verbatim in
  `Proofs/LeftInterface.lean` with identical names and signatures; declarations of `RightInterface`
  (verbatim `KKR`, TH-000101 v3) are re-stated verbatim in `Proofs/RightInterface.lean`.

  This module only provides the two namespaces so that `Theory.lean` imports a single interface module;
  it declares no new content. Because Lean shares one global environment, the full verbatim copies must live
  in exactly one module — `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean` — to avoid duplicate
  declarations.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace RACI

end RACI

namespace KKR

end KKR
