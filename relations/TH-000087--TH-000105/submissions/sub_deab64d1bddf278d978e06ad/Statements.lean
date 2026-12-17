import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open scoped BigOperators

/-- Poisson weights are squared amplitudes (for `0 ≤ S`). -/
def fcSqStatement : Prop :=
  ∀ (S : ℝ), 0 ≤ S → ∀ v : ℕ, FCPOIS.fcIntensity S v = (fcAmp S v) ^ 2

/-- Parseval/normalisation for the Poisson amplitudes: `∑_v fcAmp S v ^ 2 = 1`. -/
def fcParsevalStatement : Prop :=
  ∀ (S : ℝ), 0 ≤ S → ∑' v : ℕ, (fcAmp S v) ^ 2 = 1

/-- The Poisson moments reused from the left endpoint: mean `= S` and variance `= S`. -/
def fcMomentsStatement : Prop :=
  ∀ S : ℝ,
    (∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity S v = S) ∧
    (∑' v : ℕ, ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v = S)

/-- The Fano profile is `D²` times the squared Fano amplitude. -/
def fanoSqStatement : Prop :=
  ∀ (D q eps : ℝ), FANO.profile D q eps = D ^ 2 * fanoShape q eps

/-- The squared Fano amplitude has its maximum `1 + q²` at `ε = 1/q` (`q ≠ 0`). -/
def fanoShapeMaxStatement : Prop :=
  ∀ (q eps : ℝ), q ≠ 0 → (fanoShape q eps = 1 + q ^ 2 ↔ eps = 1 / q)

/-- Cauchy–Schwarz bound on the squared Fano amplitude. -/
def fanoShapeBoundStatement : Prop :=
  ∀ (q eps : ℝ), fanoShape q eps ≤ 1 + q ^ 2

/-- For `q = 0` the profile is strictly below `D²` at every finite `ε` (no finite
maximum). -/
def fanoQZeroStrictStatement : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ eps : ℝ, FANO.profile D 0 eps < D ^ 2

/-- Degenerate limit of the Poisson family: at `S = 0` the weight is a point mass
at `v = 0`. -/
def fcDeltaZeroStatement : Prop :=
  FCPOIS.fcIntensity 0 0 = 1 ∧ ∀ v : ℕ, FCPOIS.fcIntensity 0 (v + 1) = 0

/-- Distinguishability: the squared Fano amplitude exceeds `1` for some `(q, ε)`,
while every Poisson weight with `0 ≤ S` is at most `1`. No parameter
identification between `S` and `q` can turn one normalization into the other. -/
def distinguishStatement : Prop :=
  (∃ q eps : ℝ, 1 < fanoShape q eps) ∧
    (∀ (S : ℝ), 0 ≤ S → ∀ v : ℕ, FCPOIS.fcIntensity S v ≤ 1)

/-- Composite relation result. -/
def ResultStatement : Prop :=
  fcSqStatement ∧ fcParsevalStatement ∧ fcMomentsStatement ∧ fanoSqStatement ∧
  fanoShapeMaxStatement ∧ fanoShapeBoundStatement ∧ fanoQZeroStrictStatement ∧
  fcDeltaZeroStatement ∧ distinguishStatement

/-- Non-empty concrete witness. -/
def witnessStatement : Prop :=
  (fcAmp 1 0) ^ 2 = FCPOIS.fcIntensity 1 0 ∧
  fanoShape 2 (1 / 2) = 5 ∧
  FANO.profile 1 2 (1 / 2) = 5 ∧
  fanoShape 0 1 = 1 / 2 ∧
  (1 : ℝ) < fanoShape 2 (1 / 2)

end ChemRelation
