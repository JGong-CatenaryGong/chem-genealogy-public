/-
  Entry module for the relation package TH-000221 × TH-000252.

  Primary declaration: `ChemRelation.Result`.

  Left endpoint:  TH-000221 v1 (Exact Factorization of the Electron–Nuclear
                  Wavefunction, namespace `EXF`, submission
                  `sub_ceb6791d793ca6372ce7c590`), copied in `Proofs/LeftInterface.lean`.
  Right endpoint: TH-000252 v1 (Aggregation Structure to Accessible-Configuration
                  Confinement, namespace `ChemLean.AIES`, submission
                  `sub_f4c76169f414a86b87a249f0`), copied in
                  `Proofs/RightInterface.lean`.

  Relation kind: `conditionalComposition`.  Under the explicit marginal-density
  potential bridge (`bridgePremise`, B1) and AIES's own hypotheses, EXF exact
  factorization/normalization in every phase gauge coexists with AIES sublevel
  inclusion and barrier monotonicity, and the AIES domains and barriers built
  from the marginal density `|χ|²` are independent of the EXF phase/gauge
  choice.  Candidate bridges B3, B4 and B5 are refuted by concrete
  counterexamples; physical universality of the density bridge (`B6`) remains
  `open` and is not assumed.
-/
import Statements
