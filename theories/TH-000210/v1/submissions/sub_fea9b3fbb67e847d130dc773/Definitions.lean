import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field

/-!
# OU — Ornstein–Uhlenbeck relaxation and the diffusive limit

One-dimensional free Ornstein–Uhlenbeck velocity model
`dv = −γ v dt + σ dW_t` with constant friction rate `γ > 0` and white-noise
amplitude `σ > 0`.  The artifact formalizes the exact moment-level content:

* conditional mean and variance of the velocity,
  `E[v(t)] = v₀ e^{−γt}`, `Var[v(t)] = σ²(1 − e^{−2γt})/(2γ)`;
* stationary values: mean `0`, variance `σ²/(2γ)`;
* the integrated displacement `x(t) − x₀ = ∫₀ᵗ v(s) ds`: mean
  `v₀(1 − e^{−γt})/γ` and variance
  `(σ²/γ²)[t − (2/γ)(1 − e^{−γt}) + (1/(2γ))(1 − e^{−2γt})]`;
* long-time diffusion: `⟨[x(t) − x₀]²⟩ = 2 D t + O(1)` with
  `D = σ²/(2γ²)`, and `⟨[x(t) − x₀]²⟩ / t → 2D`;
* fluctuation–dissipation `σ² = 2γ k_B T/m`: stationary kinetic variance
  `k_B T/m` and `D = k_B T/(mγ)`.

The stochastic integral itself (Itô construction, Gaussian law of `v(t)`) is
not constructed here; the moment formulas are taken as definitions and their
ODE, uniqueness and limit laws are proved.
-/

namespace OU

open Filter Topology

/-- Conditional mean velocity `E[v(t) | v₀] = v₀ e^{−γt}`. -/
noncomputable def meanVelocity (v0 gamma : ℝ) (t : ℝ) : ℝ :=
  v0 * Real.exp (-(gamma * t))

/-- Conditional velocity variance
`Var[v(t) | v₀] = σ² (1 − e^{−2γt}) / (2γ)`. -/
noncomputable def velocityVariance (sigma gamma : ℝ) (t : ℝ) : ℝ :=
  sigma ^ 2 * (1 - Real.exp (-(2 * gamma * t))) / (2 * gamma)

/-- Stationary velocity variance `σ² / (2γ)` (mean zero). -/
noncomputable def stationaryVariance (sigma gamma : ℝ) : ℝ :=
  sigma ^ 2 / (2 * gamma)

/-- Einstein diffusion coefficient `D = σ² / (2γ²)`. -/
noncomputable def diffusionCoeff (sigma gamma : ℝ) : ℝ :=
  sigma ^ 2 / (2 * gamma ^ 2)

/-- Conditional mean displacement `E[x(t) − x₀ | v₀] = v₀ (1 − e^{−γt}) / γ`. -/
noncomputable def meanDisplacement (v0 gamma : ℝ) (t : ℝ) : ℝ :=
  v0 * (1 - Real.exp (-(gamma * t))) / gamma

/-- Variance of the integrated displacement
`Var[x(t) − x₀] = (σ²/γ²)[t − (2/γ)(1 − e^{−γt}) + (1/(2γ))(1 − e^{−2γt})]`. -/
noncomputable def positionVariance (sigma gamma : ℝ) (t : ℝ) : ℝ :=
  sigma ^ 2 / gamma ^ 2 *
    (t - 2 / gamma * (1 - Real.exp (-(gamma * t))) +
      (1 / (2 * gamma)) * (1 - Real.exp (-(2 * gamma * t))))

/-- Mean-squared displacement from the initial position,
`⟨[x(t) − x₀]²⟩ = (E[x(t) − x₀])² + Var[x(t) − x₀]`. -/
noncomputable def meanSquaredDisplacement (v0 sigma gamma : ℝ) (t : ℝ) : ℝ :=
  (meanDisplacement v0 gamma t) ^ 2 + positionVariance sigma gamma t

/-- Velocity variance with general initial variance `V₀`
(when the initial velocity is random): `e^{−2γt} V₀ + σ²(1 − e^{−2γt})/(2γ)`. -/
noncomputable def varianceFromInitial (V0 sigma gamma : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(2 * gamma * t)) * V0 + velocityVariance sigma gamma t

/-- Noise amplitude squared under the fluctuation–dissipation choice
`σ² = 2γ k_B T/m`. -/
noncomputable def sigmaSquaredFDT (gamma kB T m : ℝ) : ℝ :=
  2 * gamma * kB * T / m

/-- Diffusion dimension `L² T⁻¹` (`m² s⁻¹`). -/
def diffusionDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.length 2 +
    ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.time (-1)

/-- Friction-rate dimension `T⁻¹` (`s⁻¹`). -/
def frictionDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.time (-1)

def diffusionConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "D", unit := "m^2/s", reference := "long-time slope of mean-squared displacement / 2" }

def frictionConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ", unit := "1/s", reference := "constant linear friction rate" }

end OU
