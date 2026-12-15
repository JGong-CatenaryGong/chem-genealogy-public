/-
  Entry module for the relation between TH-000025 (Einstein A/B Coefficient
  Detailed-Balance Relation, version 3) and TH-000087 (Franck–Condon Factors
  and Huang–Rhys Poisson Distribution, version 3).

  The proved relation is a `mathematicalCoincidence`: under the explicit formal
  symbol convention B1 (`g1=v+1`, `g2=S`, `B12=P_{v+1}`, `B21=P_v`), the
  right-hand Poisson shift identity `FCPOIS.fcIntensity_succ_mul` instantiates
  the left-hand detailed-balance predicate `Einstein.detailedBalance`, and the
  left-hand biconditional `Einstein.absorptionCoefficient_eq_iff` yields the
  card absorption coefficient equality (`ChemRelation.Result`).  The concrete
  witness is `ChemRelation.witnessTwoLevel` at `S=2, v=1`
  (`ChemRelation.witness_values`, `ChemRelation.witness_Result`).  Boundary
  lemmas `ChemRelation.boundary_zero_B_not_in_map` and
  `ChemRelation.boundary_S_zero_g2_not_pos` delimit the formal map; no physical
  Einstein-to-Franck–Condon identification is asserted.
-/
import Definitions
import Proofs
import Statements
