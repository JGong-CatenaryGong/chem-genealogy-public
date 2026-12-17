import Definitions

/-!
# SGM — statements
-/

namespace SGM

open scoped BigOperators

/-- Squared-gradient objective is nonnegative. -/
def gradSqNonnegStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), 0 ≤ gradSq M κ

/-- `J(κ) = 0` iff `κ` is an SCF stationary point (`G(κ) = 0`). -/
def gradSqEqZeroIffStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), gradSq M κ = 0 ↔ IsSCF M κ

/-- Every local energy minimum is an SCF stationary point. -/
def localMinSCFStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsLocalMin M.E κ → IsSCF M κ

/-- Every global energy minimum is an SCF stationary point. -/
def globalMinSCFStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsGlobalMin M κ → IsSCF M κ

/-- Every local energy minimum is a zero of `J`. -/
def localMinGradSqZeroStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsLocalMin M.E κ → gradSq M κ = 0

/-- Every global energy minimum is a zero of `J`. -/
def globalMinGradSqZeroStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsGlobalMin M κ → gradSq M κ = 0

/-- At a stationary point with a negative Hessian direction, the point is not a
local energy minimum. -/
def saddleNotLocalMinStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ →
    (∃ w : Rot K, M.H κ w < 0) → ¬ IsLocalMin M.E κ

/-- At a stationary point with a positive Hessian direction, the point is not a
local energy maximum. -/
def saddleNotLocalMaxStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ →
    (∃ v : Rot K, 0 < M.H κ v) → ¬ IsLocalMax M.E κ

/-- A second-order saddle SCF solution is neither a local minimum nor a local
maximum of the energy. -/
def saddleNotExtremumStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ → IsSaddle M κ →
    ¬ IsLocalMin M.E κ ∧ ¬ IsLocalMax M.E κ

/-- Stationarity alone does not fix a universal saddle order: there are SCF
stationary points whose Hessian is indefinite (one positive and one negative
direction) and SCF stationary points whose Hessian is negative semidefinite in
every direction. -/
def saddleOrderNotUniversalStatement : Prop :=
  (∃ (M : RotationModel 2) (κ : Rot 2),
      IsSCF M κ ∧ (∃ v : Rot 2, 0 < M.H κ v) ∧ (∃ w : Rot 2, M.H κ w < 0)) ∧
  (∃ (M : RotationModel 2) (κ : Rot 2),
      IsSCF M κ ∧ (∃ w : Rot 2, M.H κ w < 0) ∧ (∀ v : Rot 2, M.H κ v ≤ 0))

/-- Composite result. -/
def ResultStatement : Prop :=
  gradSqNonnegStatement ∧ gradSqEqZeroIffStatement ∧ localMinSCFStatement ∧
  globalMinSCFStatement ∧ localMinGradSqZeroStatement ∧ globalMinGradSqZeroStatement ∧
  saddleNotLocalMinStatement ∧ saddleNotLocalMaxStatement ∧
  saddleNotExtremumStatement ∧ saddleOrderNotUniversalStatement

/-- Concrete witness: the `K = 1` definite quadratic model has its global minimum
at the origin with `J = 0`; the `K = 2` indefinite model has an SCF saddle at the
origin with `J = 0` (`H(x,y) = x² − y²`), not a local energy minimum/maximum,
whose `J`-zero set is exactly the origin; the negative-definite model has an SCF
local maximum with `J = 0` and `H ≤ 0` everywhere. -/
def witnessStatement : Prop :=
  IsSCF minModel 0 ∧ IsGlobalMin minModel 0 ∧ gradSq minModel 0 = 0 ∧
  IsSCF saddleModel 0 ∧ IsSaddle saddleModel 0 ∧
  (¬ IsLocalMin saddleModel.E 0) ∧ (¬ IsLocalMax saddleModel.E 0) ∧
  gradSq saddleModel 0 = 0 ∧
  (∀ κ : Rot 2, gradSq saddleModel κ = 0 ↔ κ = 0) ∧
  saddleModel.H 0 (coordDir 0) = 1 ∧ saddleModel.H 0 (coordDir 1) = -1 ∧
  IsSCF negModel 0 ∧ gradSq negModel 0 = 0 ∧
  (∀ v : Rot 2, negModel.H 0 v ≤ 0) ∧
  (∃ w : Rot 2, negModel.H 0 w < 0)

end SGM
