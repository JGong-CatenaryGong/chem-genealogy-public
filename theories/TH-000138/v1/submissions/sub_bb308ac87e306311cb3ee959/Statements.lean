import Definitions

/-!
# Statement forms for the parent–daughter equilibrium theory (card `TH-000138`)

Each `Prop` below is the Lean rendering of one sentence of the theory card; the proofs
live in `Proofs/`.  Hypotheses such as `lam₂ > lam₁ > 0`, `N₁(0) ≠ 0` and `t > 0` are kept
explicit at the theorem level (see `Proofs/Limits.lean`), never hidden in a structure.
-/

namespace EQChain

open Filter Topology

/-- Card: the long-time nucleus-number ratio tends to `λ₁/(λ₂-λ₁)`. -/
def NumberRatioLimitStatement (N₁₀ lam₁ lam₂ : ℝ) : Prop :=
  Tendsto (fun t : ℝ => numberRatio N₁₀ lam₁ lam₂ t) atTop
    (nhds (transientNumberRatioLimit lam₁ lam₂))

/-- Card: `A₂/A₁ = λ₂N₂/(λ₁N₁) → λ₂/(λ₂-λ₁)`. -/
def ActivityRatioLimitStatement (N₁₀ lam₁ lam₂ : ℝ) : Prop :=
  Tendsto (fun t : ℝ => activityRatio N₁₀ lam₁ lam₂ t) atTop
    (nhds (transientActivityRatioLimit lam₁ lam₂))

/-- Card: additional initial-daughter terms decay as `e^{-λ₂t}` and do not alter the
long-time ratio. -/
def SeededNumberRatioStatement (N₁₀ N₂₀ lam₁ lam₂ : ℝ) : Prop :=
  Tendsto (fun t : ℝ => seededNumberRatio N₁₀ N₂₀ lam₁ lam₂ t) atTop
      (nhds (transientNumberRatioLimit lam₁ lam₂)) ∧
    Tendsto (fun t : ℝ => N₂₀ * Real.exp (-(lam₂ * t))) atTop (nhds 0)

/-- Card: these are asymptotic regimes, not exact equilibrium at every finite time — the
ratio stays strictly below its limit for all `t > 0` and vanishes at `t = 0`. -/
def FiniteTimeNonEquilibriumStatement (N₁₀ lam₁ lam₂ : ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → numberRatio N₁₀ lam₁ lam₂ t < transientNumberRatioLimit lam₁ lam₂) ∧
    numberRatio N₁₀ lam₁ lam₂ 0 = 0

/-- Card, secular regime `λ₂ ≫ λ₁`: `A₂ ≈ A₁`, i.e. the activity ratio tends to `1` in the
limit `λ₂ → ∞` at fixed positive time. -/
def SecularActivityRatioStatement (N₁₀ lam₁ : ℝ) (t : ℝ) : Prop :=
  Tendsto (fun lam₂ : ℝ => activityRatio N₁₀ lam₁ lam₂ t) atTop (nhds 1)

/-- Card, secular regime: `A₂(t)` itself is carried onto the parent activity
`A₁(t) = λ₁N₁(0)e^{-λ₁t}` in the limit `λ₂ → ∞`. -/
def SecularActivityStatement (N₁₀ lam₁ : ℝ) (t : ℝ) : Prop :=
  Tendsto (fun lam₂ : ℝ => daughterActivity N₁₀ lam₁ lam₂ t) atTop
    (nhds (parentActivity N₁₀ lam₁ t))

/-- Card, secular regime: `N₂ ≈ (λ₁/λ₂)N₁`, stated as the ratio
`N₂/((λ₁/λ₂)N₁) → 1` in the limit `λ₂ → ∞`. -/
def SecularNumberStatement (N₁₀ lam₁ : ℝ) (t : ℝ) : Prop :=
  Tendsto
    (fun lam₂ : ℝ =>
      daughterNumber N₁₀ lam₁ lam₂ t / (secularNumberSurrogate lam₁ lam₂ * parentNumber N₁₀ lam₁ t))
    atTop (nhds 1)

/-- Card: the same ratio is *not* claimed for `λ₂ ≤ λ₁`; when `λ₂ < λ₁` the ratio actually
diverges, so no finite equilibrium ratio exists. -/
def InvertedRegimeStatement (N₁₀ lam₁ lam₂ : ℝ) : Prop :=
  Tendsto (fun t : ℝ => numberRatio N₁₀ lam₁ lam₂ t) atTop atTop

/-- Conjunction of the transient-regime statements of the card. -/
def MainStatement (N₁₀ lam₁ lam₂ : ℝ) : Prop :=
  NumberRatioLimitStatement N₁₀ lam₁ lam₂ ∧ ActivityRatioLimitStatement N₁₀ lam₁ lam₂ ∧
    FiniteTimeNonEquilibriumStatement N₁₀ lam₁ lam₂

/-- Non-vacuity: a concrete admissible parameter set exists, the ratio starts at `0`, its
limit is strictly positive, and the ratio is already positive at `t = 1`. -/
def NontrivialityStatement : Prop :=
  ∃ N₁₀ lam₁ lam₂ : ℝ,
    0 < N₁₀ ∧ 0 < lam₁ ∧ lam₁ < lam₂ ∧ numberRatio N₁₀ lam₁ lam₂ 0 = 0 ∧
      0 < transientNumberRatioLimit lam₁ lam₂ ∧ 0 < numberRatio N₁₀ lam₁ lam₂ 1

end EQChain
