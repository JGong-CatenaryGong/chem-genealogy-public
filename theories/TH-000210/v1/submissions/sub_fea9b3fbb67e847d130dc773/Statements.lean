import Definitions

/-!
# OU — statements
-/

namespace OU

open Filter Topology

/-- The OU mean solves `m' = −γ m`. -/
def meanOdeStatement : Prop :=
  ∀ (v0 gamma : ℝ) (t : ℝ),
    HasDerivAt (meanVelocity v0 gamma) (-(gamma * meanVelocity v0 gamma t)) t

/-- The OU variance solves `V' = σ² − 2γ V`. -/
def varianceOdeStatement : Prop :=
  ∀ (sigma gamma : ℝ), 0 < gamma → ∀ t : ℝ,
    HasDerivAt (velocityVariance sigma gamma)
      (sigma ^ 2 - 2 * gamma * velocityVariance sigma gamma t) t

/-- Initial conditional variance vanishes. -/
def varianceInitialStatement : Prop :=
  ∀ (sigma gamma : ℝ), velocityVariance sigma gamma 0 = 0

/-- Mean velocity relaxes to zero. -/
def meanLimitStatement : Prop :=
  ∀ (v0 gamma : ℝ), 0 < gamma → Tendsto (meanVelocity v0 gamma) atTop (𝓝 0)

/-- Variance relaxes to the stationary variance `σ²/(2γ)`. -/
def varianceLimitStatement : Prop :=
  ∀ (sigma gamma : ℝ), 0 < gamma →
    Tendsto (velocityVariance sigma gamma) atTop (𝓝 (stationaryVariance sigma gamma))

/-- Stationary variance solves the stationarity equation `σ² − 2γ V = 0`. -/
def stationaryVarianceStatement : Prop :=
  ∀ (sigma gamma : ℝ), 0 < gamma →
    sigma ^ 2 - 2 * gamma * stationaryVariance sigma gamma = 0

/-- Starting from the stationary variance, the variance is preserved at all times. -/
def stationaryPreservedStatement : Prop :=
  ∀ (sigma gamma : ℝ), 0 < gamma → ∀ t : ℝ,
    varianceFromInitial (stationaryVariance sigma gamma) sigma gamma t =
      stationaryVariance sigma gamma

/-- Uniqueness of the velocity mean: any differentiable `f` with `f' = −γ f` and
`f 0 = v0` equals `v0 e^{−γt}`. -/
def meanUniqueStatement : Prop :=
  ∀ (v0 gamma : ℝ) (f : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt f (-(gamma * f t)) t) → f 0 = v0 →
    ∀ t : ℝ, f t = meanVelocity v0 gamma t

/-- Uniqueness of the variance ODE: any differentiable `f` with
`f' = σ² − 2γ f` and `f 0 = V₀` equals `e^{−2γt} V₀ + σ²(1 − e^{−2γt})/(2γ)`. -/
def varianceUniqueStatement : Prop :=
  ∀ (V0 sigma gamma : ℝ), 0 < gamma → ∀ (f : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt f (sigma ^ 2 - 2 * gamma * f t) t) → f 0 = V0 →
    ∀ t : ℝ, f t = varianceFromInitial V0 sigma gamma t

/-- The mean displacement has derivative equal to the mean velocity. -/
def meanDisplacementOdeStatement : Prop :=
  ∀ (v0 gamma : ℝ), 0 < gamma → ∀ t : ℝ,
    HasDerivAt (meanDisplacement v0 gamma) (meanVelocity v0 gamma t) t

/-- Long-time asymptotics: `⟨[x(t) − x₀]²⟩ − 2Dt` converges to a finite constant. -/
def msdAsymptoticStatement : Prop :=
  ∀ (v0 sigma gamma : ℝ), 0 < gamma →
    Tendsto
      (fun t : ℝ => meanSquaredDisplacement v0 sigma gamma t - 2 * diffusionCoeff sigma gamma * t)
      atTop (𝓝 (v0 ^ 2 / gamma ^ 2 - 3 * sigma ^ 2 / (2 * gamma ^ 3)))

/-- Long-time diffusive law: `⟨[x(t) − x₀]²⟩ / t → 2D = σ²/γ²`. -/
def msdRatioStatement : Prop :=
  ∀ (v0 sigma gamma : ℝ), 0 < gamma →
    Tendsto (fun t : ℝ => meanSquaredDisplacement v0 sigma gamma t / t) atTop
      (𝓝 (2 * diffusionCoeff sigma gamma))

/-- Fluctuation–dissipation choice `σ² = 2γ k_B T/m`: stationary kinetic variance
`k_B T/m` and Einstein diffusion coefficient `D = k_B T/(mγ)`. -/
def fdtStatement : Prop :=
  ∀ (sigma gamma kB T m : ℝ), 0 < gamma → 0 < m →
    sigma ^ 2 = 2 * gamma * kB * T / m →
    stationaryVariance sigma gamma = kB * T / m ∧
      diffusionCoeff sigma gamma = kB * T / (m * gamma)

/-- Composite result. -/
def ResultStatement : Prop :=
  meanOdeStatement ∧ varianceOdeStatement ∧ varianceInitialStatement ∧
  meanLimitStatement ∧ varianceLimitStatement ∧ stationaryVarianceStatement ∧
  stationaryPreservedStatement ∧ meanUniqueStatement ∧ varianceUniqueStatement ∧
  meanDisplacementOdeStatement ∧ msdAsymptoticStatement ∧ msdRatioStatement ∧
  fdtStatement

/-- Non-empty concrete witness: `σ = 2`, `γ = 1`, `v₀ = 1`, `t = 1`. -/
def witnessStatement : Prop :=
  meanVelocity 1 1 1 = Real.exp (-1) ∧
  stationaryVariance 2 1 = 2 ∧
  diffusionCoeff 2 1 = 2 ∧
  (1 : ℝ) ^ 2 / 1 ^ 2 - 3 * 2 ^ 2 / (2 * 1 ^ 3) = -5 ∧
  varianceFromInitial (stationaryVariance 2 1) 2 1 1 = stationaryVariance 2 1

end OU
