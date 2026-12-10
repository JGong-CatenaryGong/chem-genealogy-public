import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Parent–daughter two-member radioactive chain: model definitions

This file fixes the model objects of the theory card `TH-000138`
("Parent–Daughter Transient and Secular Equilibrium Regimes").

Decay constants are written `lam₁` and `lam₂` in Lean (the identifier `λ` is the lambda
token in Lean 4), and stand for the card's $\lambda_1$ and $\lambda_2$.

The kernel type `ChemLean.Kernel.ConcentrationTrajectory` is reused as the carrier of a
species amount trajectory; here the "concentration" is read as a nucleus count and the
`QuantityConvention` field is specialised accordingly.  All other objects are introduced
as local provisional definitions, see `report.json`.

* `parentNumber N₁₀ lam₁ t`   : `N₁(t) = N₁(0) e^{-λ₁ t}`
* `daughterNumber N₁₀ lam₁ lam₂ t` : `N₂(t) = λ₁ N₁(0) (e^{-λ₁ t} - e^{-λ₂ t}) / (λ₂ - λ₁)`
* `seededDaughterNumber`     : the same with an extra initial daughter term `N₂(0) e^{-λ₂ t}`
* `parentActivity`, `daughterActivity` : `Aᵢ = λᵢ Nᵢ`
* `numberRatio`, `activityRatio`       : `N₂/N₁` and `A₂/A₁ = λ₂N₂/(λ₁N₁)`
-/

namespace EQChain

open ChemLean.Kernel

/-- Parent nucleus-number trajectory `N₁(t) = N₁(0) e^{-λ₁ t}`, carried as a kernel
`ConcentrationTrajectory` whose convention records that the amount is a nucleus count. -/
noncomputable def parentTrajectory (N₁₀ lam₁ : ℝ) : ConcentrationTrajectory where
  conc := fun t => N₁₀ * Real.exp (-(lam₁ * t))
  convention :=
    { symbol := "N₁(t)"
      unit := "nucleus count (dimensionless number of nuclei)"
      reference := "closed two-member chain, pure parent at t = 0" }

/-- Daughter nucleus-number trajectory
`N₂(t) = λ₁ N₁(0) (e^{-λ₁ t} - e^{-λ₂ t}) / (λ₂ - λ₁)` for zero initial daughter,
carried as a kernel `ConcentrationTrajectory`. -/
noncomputable def daughterTrajectory (N₁₀ lam₁ lam₂ : ℝ) : ConcentrationTrajectory where
  conc := fun t => lam₁ * N₁₀ * (Real.exp (-(lam₁ * t)) - Real.exp (-(lam₂ * t))) / (lam₂ - lam₁)
  convention :=
    { symbol := "N₂(t)"
      unit := "nucleus count (dimensionless number of nuclei)"
      reference := "closed two-member chain, zero initial daughter" }

/-- Parent nucleus number `N₁(t)`. -/
noncomputable def parentNumber (N₁₀ lam₁ : ℝ) (t : ℝ) : ℝ :=
  (parentTrajectory N₁₀ lam₁).conc t

/-- Daughter nucleus number `N₂(t)`, zero initial daughter. -/
noncomputable def daughterNumber (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  (daughterTrajectory N₁₀ lam₁ lam₂).conc t

/-- Daughter nucleus number including an additional initial-daughter term
`N₂(0) e^{-λ₂ t}`; this is the "additional initial daughter terms" of the card. -/
noncomputable def seededDaughterNumber (N₁₀ N₂₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  daughterNumber N₁₀ lam₁ lam₂ t + N₂₀ * Real.exp (-(lam₂ * t))

/-- Parent activity `A₁(t) = λ₁ N₁(t)`. -/
noncomputable def parentActivity (N₁₀ lam₁ : ℝ) (t : ℝ) : ℝ := lam₁ * parentNumber N₁₀ lam₁ t

/-- Daughter activity `A₂(t) = λ₂ N₂(t)`. -/
noncomputable def daughterActivity (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  lam₂ * daughterNumber N₁₀ lam₁ lam₂ t

/-- The nucleus-number ratio `N₂(t)/N₁(t)`. -/
noncomputable def numberRatio (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  daughterNumber N₁₀ lam₁ lam₂ t / parentNumber N₁₀ lam₁ t

/-- The nucleus-number ratio when an additional initial-daughter term is present. -/
noncomputable def seededNumberRatio (N₁₀ N₂₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  seededDaughterNumber N₁₀ N₂₀ lam₁ lam₂ t / parentNumber N₁₀ lam₁ t

/-- The activity ratio `A₂(t)/A₁(t) = λ₂N₂(t)/(λ₁N₁(t))`. -/
noncomputable def activityRatio (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) : ℝ :=
  daughterActivity N₁₀ lam₁ lam₂ t / parentActivity N₁₀ lam₁ t

/-- Transient long-time limit of the nucleus-number ratio, `λ₁/(λ₂ - λ₁)`. -/
noncomputable def transientNumberRatioLimit (lam₁ lam₂ : ℝ) : ℝ := lam₁ / (lam₂ - lam₁)

/-- Transient long-time limit of the activity ratio, `λ₂/(λ₂ - λ₁)`. -/
noncomputable def transientActivityRatioLimit (lam₁ lam₂ : ℝ) : ℝ := lam₂ / (lam₂ - lam₁)

/-- Secular surrogate `λ₁/λ₂` for the nucleus-number ratio: in the secular regime
`λ₂ ≫ λ₁` the card states `N₂ ≈ (λ₁/λ₂) N₁`. -/
noncomputable def secularNumberSurrogate (lam₁ lam₂ : ℝ) : ℝ := lam₁ / lam₂

end EQChain
