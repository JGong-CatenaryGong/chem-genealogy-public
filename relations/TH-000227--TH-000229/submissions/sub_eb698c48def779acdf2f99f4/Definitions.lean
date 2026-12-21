import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Circle

/-!
# Relation definitions: adiabatic connection and natural-orbital truncation

The bridge identifies the one-dimensional state coordinate of the concrete
left adiabatic-connection path `ChemLean.ACHYB.linearWitness` with a family of
coefficient operators in the finite-dimensional real two-electron model of
`NO`.  The family is obtained by rotating the natural-orbital basis of the
right witness state `NO.diagOp NO.witnessC`; rotations preserve the one-particle
reduced density operator `NO.rdmOp`.
-/

namespace ChemRelation

open NO ChemLean.ACHYB

noncomputable section

/-- Orthogonal rotation of the real two-dimensional orbital space `NO.Orb 2`
by angle `θ`, obtained by conjugating complex rotation on `ℂ` with the
orthonormal basis `NO.orbBasis 2`. -/
def rotEquiv (θ : ℝ) : Orb 2 ≃ₗᵢ[ℝ] Orb 2 :=
  (Complex.isometryOfOrthonormal (orbBasis 2)).symm.trans
    ((rotation (Circle.exp θ)).trans
      (Complex.isometryOfOrthonormal (orbBasis 2)))

/-- Bridge state map: the left path coordinate `ψ` is represented by the right
coefficient operator `diagOp witnessC ∘ rot(ψ π/2)`.  The angle is rescaled so
that the left unit interval `[0,1]` corresponds to a quarter-turn in the
natural-orbital basis. -/
def pathCoeff (ψ : ℝ) : CoeffOp 2 :=
  (diagOp witnessC).comp (rotEquiv (ψ * Real.pi / 2)).toLinearMap

/-- A bridge model for the relation: an identification of the left path state
coordinate with right coefficient operators, together with the definitional
dictionary that the selected representative is the rotation family
`pathCoeff`.  The field `toCoeff_eq` is the explicit bridge premise used by the
main theorem; it is satisfiable, as witnessed by `ChemRelation.pathBridge`. -/
structure BridgeData where
  toCoeff : ℝ → CoeffOp 2
  toCoeff_eq : ∀ ψ : ℝ, toCoeff ψ = pathCoeff ψ

/-- The canonical bridge model using the rotation family itself. -/
def pathBridge : BridgeData where
  toCoeff := pathCoeff
  toCoeff_eq := fun _ => rfl

end

end ChemRelation

namespace ChemRelation

open NO ChemLean.ACHYB
open MeasureTheory Set
open scoped Interval

/-- A second admissible left path with the same degenerate energy functional as
`ChemLean.ACHYB.linearWitness`, but selecting the constant ground state `0`.
Because `energyAt linearWitness lam ψ = 3 * lam` for every `ψ`, both the moving
path `linearWitness` and this constant path satisfy the left model fields. -/
def constantPath : ChemLean.ACHYB.AdiabaticConnectionPath where
  State := ℝ
  Density := Unit
  densityOf := fun _ => ()
  admissible := fun _ => True
  kineticExpectation := fun _ => 0
  eeInteractionExpectation := fun ψ => 3 + 2 * ψ
  externalPotential := fun lam ψ => -(2 * lam * ψ)
  referenceDensity := ()
  groundState := fun _ => (0 : ℝ)
  groundState_admissible := by
    intro lam hlam
    trivial
  density_fixed := by
    intro lam hlam
    rfl
  groundState_minimizes := by
    intro lam hlam ψ hψ
    have hEq : (0 : ℝ) + lam * (3 + 2 * (0 : ℝ)) + -(2 * lam * (0 : ℝ)) =
        (0 : ℝ) + lam * (3 + 2 * ψ) + -(2 * lam * ψ) := by ring
    exact le_of_eq hEq
  hartreeEnergy := 1
  integrability_W := by
    show IntervalIntegrable (fun lam : ℝ => (3 + 2 * (0 : ℝ)) - 1) volume 0 1
    have hcont : Continuous (fun lam : ℝ => (3 + 2 * (0 : ℝ)) - 1) :=
      continuous_const
    exact hcont.intervalIntegrable 0 1


/-- Main relation statement for a bridge model `B`. -/
def ResultStatement (B : BridgeData) : Prop :=
  (∀ lam : ℝ,
      rdmOp (B.toCoeff (linearWitness.groundState lam)) =
        rdmOp (diagOp witnessC)) ∧
    (∀ (lam : ℝ) (i : Fin 2),
      rdmOp (B.toCoeff (linearWitness.groundState lam)) (orbBasis 2 i) =
        natOcc witnessC i • orbBasis 2 i) ∧
    (natOcc witnessC 0 = 32 / 25 ∧ natOcc witnessC 1 = 18 / 25 ∧
      (∑ i : Fin 2, natOcc witnessC i) = 2) ∧
    (correlationEnergy linearWitness = 1 ∧
      xcEnergy linearWitness = 3 ∧ exactExchange linearWitness = 2) ∧
    (hsSq (diagOp witnessC - truncOp 1 witnessC) = 9 / 25 ∧
      RankLe (normalizedTrunc 1 witnessC) 1 ∧
      hsSq (diagOp witnessC - normalizedTrunc 1 witnessC) = 2 / 5) ∧
    (B.toCoeff (linearWitness.groundState 0) = diagOp witnessC ∧
      B.toCoeff (linearWitness.groundState 1) ≠
        B.toCoeff (linearWitness.groundState 0)) ∧
    (correlationEnergy linearWitness ≠
        hsSq (diagOp witnessC - truncOp 1 witnessC) ∧
      correlationEnergy linearWitness ≠
        hsSq (diagOp witnessC - normalizedTrunc 1 witnessC)) ∧
    (correlationEnergy constantPath = 0 ∧
      (∀ lam : ℝ,
        rdmOp (B.toCoeff (constantPath.groundState lam)) =
          rdmOp (B.toCoeff (linearWitness.groundState lam))))

end ChemRelation
