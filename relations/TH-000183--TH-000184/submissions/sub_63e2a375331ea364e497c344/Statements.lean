import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open Filter
open scoped Topology

/-- Steady-state rate law reused: `v = k_uni([M]) [A]`, i.e. the rate is linear in
`[A]` with coefficient `lindRate mech M`. -/
def steadyStateRateStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (A : ℝ) (M : ℝ), 0 < M →
    LINDEMANN.productRate mech A M = lindRate mech M * A

/-- `k_uni([M]) > 0` for `[M] > 0`: the FIRSTORDER `k>0` hypothesis is met. -/
def ratePosStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (M : ℝ), 0 < M → 0 < lindRate mech M

/-- At finite `[M]` the effective coefficient is strictly below the
high-pressure constant `k∞`. -/
def rateBelowHighPressureStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (M : ℝ), 0 < M →
    lindRate mech M < highPressureRate mech

/-- The composed Lindemann trajectory solves the first-order law
`d[A]/dt = −v = −k_uni([M]) [A]` and starts at `C₀`. -/
def consumptionOdeStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (M : ℝ), 0 < M → ∀ C0 : ℝ,
    (∀ t : ℝ, HasDerivAt (fun t => lindConc mech M C0 t)
      (-(LINDEMANN.productRate mech (lindConc mech M C0 t) M)) t) ∧
    lindConc mech M C0 0 = C0

/-- Uniqueness composed: any solution of the Lindemann depletion law
`f' = −v(f, [M])` with `f(0) = C₀` equals the first-order exponential
`lindConc`. -/
def lindemannUniqueStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (M : ℝ), 0 < M → ∀ (f : ℝ → ℝ) (C0 : ℝ),
    (∀ t : ℝ, HasDerivAt f (-(LINDEMANN.productRate mech (f t) M)) t) → f 0 = C0 →
      ∀ t : ℝ, f t = lindConc mech M C0 t

/-- Half-life shift law at fixed `[M]`: from any start `t₀` the reactant
concentration halves after `lindHalfLife mech M`. -/
def halfLifeShiftStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism) (M : ℝ), 0 < M → ∀ (C0 : ℝ), C0 ≠ 0 →
    ∀ t0 : ℝ, lindConc mech M C0 (t0 + lindHalfLife mech M) = lindConc mech M C0 t0 / 2

/-- High-pressure limit of the first-order half-life:
`ln 2 / k_uni([M]) → ln 2 / k∞` as `[M] → ∞`. -/
def halfLifeLimitStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism),
    Tendsto (fun M : ℝ => lindHalfLife mech M) atTop
      (𝓝 (FIRSTORDER.halfLife (highPressureRate mech)))

/-- The effective coefficient is not constant in `[M]`: distinct pressures give
distinct first-order rate constants. -/
def rateNotConstantStatement : Prop :=
  ∀ (mech : LINDEMANN.LindemannMechanism),
    ∃ M1 M2 : ℝ, 0 < M1 ∧ M1 < M2 ∧ lindRate mech M1 < lindRate mech M2

/-- Composite relation result. -/
def ResultStatement : Prop :=
  steadyStateRateStatement ∧ ratePosStatement ∧ rateBelowHighPressureStatement ∧
  consumptionOdeStatement ∧ lindemannUniqueStatement ∧ halfLifeShiftStatement ∧
  halfLifeLimitStatement ∧ rateNotConstantStatement

/-- Non-empty concrete witness on the benchmark mechanism. -/
def witnessStatement : Prop :=
  lindRate LINDEMANN.benchmarkMechanism 1 = 3 / 2 ∧
  highPressureRate LINDEMANN.benchmarkMechanism = 6 ∧
  lindConc LINDEMANN.benchmarkMechanism 1 4 0 = 4 ∧
  lindConc LINDEMANN.benchmarkMechanism 1 4
    (0 + lindHalfLife LINDEMANN.benchmarkMechanism 1) = 2

end ChemRelation
