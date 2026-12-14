/-
  Proof entry point for TH-000217: Matrix Product State Variational Energy Bounds.

  The main theorem proofs (`variational_upper_bound`, `manifoldEnergy_antitone`,
  `exact_recovery_of_maxSchmidtRank_le`, `exact_recovery_of_cutRank_bound`) are
  developed in `Statements.lean`; explicit tensor-factor zero-padding lemmas and
  the concrete two-level witness are in `Proofs/Auxiliary.lean`.

  TH-000217 证明入口：主定理证明位于 `Statements.lean`；
  显式键分解的零填充引理与二维具体见证位于 `Proofs/Auxiliary.lean`。
-/
import Proofs.Auxiliary
