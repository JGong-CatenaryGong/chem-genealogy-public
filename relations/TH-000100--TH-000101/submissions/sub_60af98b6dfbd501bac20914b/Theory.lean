/-
  Entry module for the relation between TH-000100 (Strickler–Berg integrated
  absorption–emission relation, version 3) and TH-000101 (Kramers–Kronig causal
  optical-response relations, version 3).

  The proved relation is a conditional composition: under the explicit optical
  bridge B1 (`ChemRelation.OpticalBridge`) identifying the squared
  Strickler–Berg refractive index with `1 + χ'(ω₀)`, the right-hand Kramers–
  Kronig theorem `KKR.dispersion_determined_by_absorption` implies that
  susceptibilities with the same absorption part have the same dispersion and
  hence yield the same left-hand `SB.bandRate` on identical band data
  (`ChemRelation.Result`).  Nonempty concrete witnesses are
  `ChemRelation.zeroBridge`, `ChemRelation.negBridge`,
  `ChemRelation.witness_concrete`, and `ChemRelation.witness_Result`.
-/
import Definitions
import Proofs
import Statements
