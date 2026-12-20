import Definitions

/-!
# ChemRelation — statements

The relation is a `mathematicalCoincidence`: both endpoints express
stationarity as the vanishing of a finite real first-variation vector, and in
both cases the sum of squared components has the same zero set. LCAO's vector
lives in the AO-coefficient space for fixed `(H,S,E)`, while SGM's vector is
the gradient in orbital-rotation space; no identification of these parameter
spaces is claimed.
-/

noncomputable section

namespace ChemRelation

open scoped BigOperators
open LCAO SGM

/-- LCAO's dual-test stationarity predicate is equivalent to vanishing of the
residual vector. -/
def lcStationaryZeroStatement : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℝ), LCAO.Stationary r ↔ r = 0

/-- The squared residual norm vanishes exactly at LCAO stationarity. -/
def residualSqZeroStatement : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℝ), residualSq r = 0 ↔ LCAO.Stationary r

/-- LCAO stationarity of the residual vector is exactly the secular equation. -/
def lcSecularStationaryStatement : Prop :=
  ∀ (n : ℕ) (H S : Fin n → Fin n → ℝ) (E : ℝ) (c : Fin n → ℝ),
    LCAO.Stationary (LCAO.residual H S E c) ↔ LCAO.Secular H S E c

/-- SGM's squared-gradient objective is the common squared residual of the
orbital-gradient vector. -/
def sgmSquaredGradientStatement : Prop :=
  ∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
    SGM.gradSq M κ = residualSq (M.G κ)

/-- In particular, LCAO stationarity of the SGM gradient vector is exactly the
SCF stationary condition. -/
def sgmStationaryZeroStatement : Prop :=
  ∀ (K : ℕ) (M : SGM.RotationModel K) (κ : SGM.Rot K),
    LCAO.Stationary (M.G κ) ↔ SGM.IsSCF M κ

/-- Composite relation result. -/
def ResultStatement : Prop :=
  lcStationaryZeroStatement ∧ residualSqZeroStatement ∧
    lcSecularStationaryStatement ∧ sgmSquaredGradientStatement ∧
    sgmStationaryZeroStatement

/-- Concrete witness distinguishing nonzero residuals and zero-gradient points:
for LCAO `n=1, H=6, S=2`, `E=3, c=1` is secular/stationary while `E=2` is not;
for SGM `minModel`, the origin has `gradSq=0` and is stationary, whereas `κ=1`
has `gradSq=1` and is not. -/
def witnessStatement : Prop :=
  LCAO.Stationary (LCAO.residual (fun _ _ : Fin 1 => (6 : ℝ))
      (fun _ _ => 2) 3 (fun _ => 1)) ∧
  ¬ LCAO.Stationary (LCAO.residual (fun _ _ : Fin 1 => (6 : ℝ))
      (fun _ _ => 2) 2 (fun _ => 1)) ∧
  SGM.gradSq SGM.minModel 0 = 0 ∧
  SGM.gradSq SGM.minModel 1 = 1 ∧
  LCAO.Stationary (SGM.minModel.G 0) ∧
  ¬ LCAO.Stationary (SGM.minModel.G 1)

end ChemRelation
