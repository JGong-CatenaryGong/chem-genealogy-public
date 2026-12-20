import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — LCAO secular stationarity (TH-000054) vs SGM squared gradient (TH-000224)

Both endpoints use a real vector of variational first variations: the LCAO
residual `LCAO.residual H S E c : Fin n → ℝ` is orthogonal to every dual test
vector at stationarity, and the SGM orbital gradient `M.G κ : Fin K → ℝ` has
squared norm zero exactly at an SCF stationary point. This bridge introduces
the common squared-vector norm used to compare the two zero criteria.
-/

noncomputable section

namespace ChemRelation

open scoped BigOperators
open LCAO SGM

/-- Squared Euclidean residual norm of a real vector, used as the common
algebraic form of LCAO's residual tests and SGM's squared gradient. -/
def residualSq {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  ∑ i, (r i) ^ 2

end ChemRelation
