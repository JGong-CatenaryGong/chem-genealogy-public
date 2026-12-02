/-
  Statements.lean -- the Standard Addition card's claims, encoded as Props.
  No proof terms live in this module.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace StandardAddition

/-- Slope decoder recovers the sensitivity for two distinct added amounts. -/
def SlopeRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) =
      M.slope

/-- The card's second decoder output `y₁ - m*x₁` equals the response at zero
    addition, i.e. the affine intercept `m*c + b` (not the blank alone). -/
def CardInterceptRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    decodeIntercept
        (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
        x₁ (responseUnderAddition M c x₁) =
      M.slope * c + M.intercept

/-- The line built from the two observations reproduces the model response at
    every added amount: `y₁ + m (x - x₁) = S(x)`. -/
def CalibrationLineStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    ∀ x : ℝ,
      responseUnderAddition M c x₁ +
          decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) *
            (x - x₁) =
        responseUnderAddition M c x

/-- Extrapolating the calibrated line to zero response lands at
    `x₀ = -(m*c + b)/m` when `m ≠ 0`. -/
def ZeroResponseExtrapolationStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (hm : M.slope ≠ 0) (c : ℝ),
    responseUnderAddition M c
        (zeroResponseAddition M.slope (M.slope * c + M.intercept)) = 0

/-- Given a measured zero-response addition `x₀` and a separately known blank,
    the unknown concentration is `c = -x₀ - b/m` when `m ≠ 0`. -/
def ConcentrationRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (hm : M.slope ≠ 0) (c x₀ : ℝ),
    responseUnderAddition M c x₀ = 0 →
      c = -x₀ - M.intercept / M.slope

/-- Non-vacuity: an explicit affine model with two distinct additions and a
    nonzero sensitivity for which both decoder outputs are recovered. -/
def NontrivialityStatement : Prop :=
  ∃ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ),
    x₁ ≠ x₂ ∧ M.slope ≠ 0 ∧
      decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) =
        M.slope ∧
      decodeIntercept
          (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
          x₁ (responseUnderAddition M c x₁) =
        M.slope * c + M.intercept

end StandardAddition
