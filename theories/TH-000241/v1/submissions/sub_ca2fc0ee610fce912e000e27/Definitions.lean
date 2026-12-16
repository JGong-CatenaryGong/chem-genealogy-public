/-
Definitions for TH-000241:
Herzberg–Teller Non-Condon Radiative Activation of a Dark State.

The electronic transition-dipole vector is truncated at first order in one
active nuclear coordinate `Q`:

  μ(Q) = μ₀ + Q • b + O(Q²),

and the omitted `O(Q²)` remainder is outside the first-order model.  The
radiative rate is taken proportional to the squared norm of the truncated
dipole, with a fixed proportionality constant `C > 0`.  A Condon-dark state is
one for which the zero-displacement dipole `μ₀` vanishes.

The environment of the nuclear coordinate is represented as a probability
measure on `ℝ` with finite first and second moments; its mean and variance are
the corresponding Bochner integrals.  These definitions are local to this
artifact, while the unit-convention records reuse `ChemLean.Kernel.Units`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace HTVIB

open MeasureTheory

noncomputable section

/-- Convention record for the active nuclear coordinate `Q`. -/
def nuclearCoordinateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "Q"
    unit := "coherent-SI length unit"
    reference := "single active nuclear coordinate for the first-order Herzberg–Teller truncation" }

/-- Convention record for the first-order radiative rate `k_r`. -/
def radiativeRateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k_r"
    unit := "s⁻¹"
    reference := "fixed electronic states and fixed proportionality constant C > 0" }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed electronic states are represented by the first-order transition-dipole
parameters `(μ₀, b)` and the fixed positive proportionality constant `C`.  No
electronic-state energies, mixing angles, or nonradiative channels are part of
this interface. -/
structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  C : ℝ
  C_pos : 0 < C
  mu0 : E
  b : E

namespace Model

/-- First-order (Condon plus linear Herzberg–Teller) truncated transition dipole
`μ(Q) = μ₀ + Q • b`; the `O(Q²)` remainder is not represented. -/
def truncatedDipole (M : Model E) (Q : ℝ) : E :=
  M.mu0 + Q • M.b

/-- First-order radiative rate `k_r(Q) = C ‖μ(Q)‖²`. -/
def radiativeRate (M : Model E) (Q : ℝ) : ℝ :=
  M.C * ‖M.truncatedDipole Q‖ ^ 2

/-- The Condon-dark condition `μ₀ = 0`. -/
def IsCondonDark (M : Model E) : Prop :=
  M.mu0 = 0

end Model

/-- A nuclear-coordinate environment: a probability measure on `ℝ` with
integrable first and second moments.  The square-integrability field is the
explicit finite-variance condition needed for the ensemble average. -/
structure Environment where
  μ : Measure ℝ
  isProbability : IsProbabilityMeasure μ
  mean_integrable : Integrable (fun q : ℝ => q) μ
  sq_integrable : Integrable (fun q : ℝ => q ^ 2) μ

namespace Environment

/-- Mean of the nuclear coordinate, `⟨Q⟩ = ∫ q dμ`. -/
def mean (Γ : Environment) : ℝ :=
  ∫ q, q ∂Γ.μ

/-- Variance of the nuclear coordinate, `σ² = ∫ (q - ⟨Q⟩)² dμ`. -/
def variance (Γ : Environment) : ℝ :=
  ∫ q, (q - Γ.mean) ^ 2 ∂Γ.μ

end Environment

end

end HTVIB
