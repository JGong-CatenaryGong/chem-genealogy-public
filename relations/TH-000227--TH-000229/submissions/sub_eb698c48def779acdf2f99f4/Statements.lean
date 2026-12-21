import Proofs

/-!
# Relation statements

`ChemRelation.Result` is the conditional composition between the left concrete
adiabatic-connection path `ChemLean.ACHYB.linearWitness` and the right
natural-orbital truncation witness `NO.diagOp NO.witnessC`.  The proof is
`ChemRelation.result` in `Proofs.lean`.

The statement records the right 1-RDM and natural occupation numbers along the
left path, the left `E_xc/E_x/E_c` values, the right rank-1 truncation errors,
and the boundary fact that two left paths with the same right 1-RDM trajectory
can have different correlation energies.  The concrete witness
`ChemRelation.Witness.witness_Result` instantiates the statement at
`ChemRelation.pathBridge`.
-/
namespace ChemRelation

open NO ChemLean.ACHYB

noncomputable section

/-- **Primary relation theorem — conditional composition.**  For every bridge
identification `B : ChemRelation.BridgeData`, the right one-particle reduced
density operator is constant along the concrete left adiabatic path; its
natural-orbital occupations are `32/25` and `18/25`; the left path has
`E_xc = 3`, `E_x = 2`, `E_c = 1`; the right rank-1 truncation has errors
`9/25` and `2/5`; the path is nonconstant; and `E_c` is numerically distinct
from both right truncation errors. -/
theorem Result (B : BridgeData) : ResultStatement B :=
  result B

/-- **Compatibility boundary.**  The right 1-RDM data are identical for the
moving path `linearWitness` and the constant path `constantPath`, while their
correlation energies are `1` and `0`.  Hence the right natural-orbital/1-RDM
data do not determine the left correlation energy; the relation cannot be a
result equivalence. -/
theorem rightData_not_determine_correlation (B : BridgeData) :
    (∀ lam : ℝ,
      rdmOp (B.toCoeff (constantPath.groundState lam)) =
        rdmOp (B.toCoeff (linearWitness.groundState lam))) ∧
      correlationEnergy constantPath = 0 ∧
      correlationEnergy linearWitness = 1 :=
  sameRightData_differentCorrelation B

namespace Witness

/-- **Non-empty concrete witness.**  The canonical bridge `pathBridge` satisfies
the full relation statement. -/
theorem witness_Result : ResultStatement pathBridge :=
  Result pathBridge

/-- The witness instantiates the concrete numerical data. -/
theorem witness_values :
    ResultStatement pathBridge ∧
      correlationEnergy linearWitness = 1 ∧
      correlationEnergy constantPath = 0 :=
  ⟨witness_Result, linearWitness_correlationEnergy,
    constantPath_correlationEnergy⟩

end Witness

end

end ChemRelation
