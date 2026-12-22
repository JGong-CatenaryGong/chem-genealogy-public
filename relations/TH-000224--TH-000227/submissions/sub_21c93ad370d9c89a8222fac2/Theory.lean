import Proofs

/-!
# ChemRelation — relation between TH-000224 (SGM) and TH-000227 (ACHYB)

**Relation kind: `conditionalComposition`.**

For an orbital-rotation model `M : SGM.RotationModel K` (TH-000224) and a
density-fixed adiabatic-connection path `P : ChemLean.ACHYB.AdiabaticConnectionPath`
(TH-000227) satisfying the explicit bridge premise
`ChemRelation.bridgePremise M P` — a bijection `SGM.Rot K ≃ P.State`
identifying the SGM energy `M.E` with the fully interacting path energy
`ChemLean.ACHYB.energyAt P 1` — the interacting ground state
`P.groundState 1` pulls back to a global minimum of `M.E`, hence
(`SGM.globalMin_isSCF`, `SGM.globalMin_gradSq_zero`) to an SCF stationary
point with vanishing squared gradient `J = 0`, while the correlation energy
keeps its exact integral form (`ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling`).
The witness pair `ChemRelation.shiftModel` / `ChemRelation.shiftPath`
(`ChemRelation.witness_instance`) shows the bridge class is inhabited, with
nonzero correlation energy `E_c = 1/6`.
-/

namespace ChemRelation

#print axioms Result
#print axioms left_boundary
#print axioms right_boundary
#print axioms witness_instance

/-- Bundled relation record. -/
structure RelationBundle where
  result : ResultStatement
  left_boundary : LeftBoundaryStatement
  right_boundary : RightBoundaryStatement
  witness : WitnessStatement

theorem relation_bundle : RelationBundle :=
  ⟨Result, left_boundary, right_boundary, witness_instance⟩

end ChemRelation
