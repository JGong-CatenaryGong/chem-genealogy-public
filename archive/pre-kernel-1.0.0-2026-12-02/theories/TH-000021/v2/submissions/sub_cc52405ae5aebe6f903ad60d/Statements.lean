import Definitions

/-!
# Statements for Standard Addition (标准加入法)

Each proposition below restates one sentence of Theory card TH-000021.

* `StandardAdditionStatement` — the unconditional core: from the two
  observations at two distinct added amounts the two-point decoder recovers
  the slope `m` and the fitted intercept of the calibration line.
* `StandardAdditionInterceptFormStatement` — the card's own formula
  `b = y₁ - m * x₁` with the recovered slope `m`, the intercept being the
  intercept of the response line.
* `StandardAdditionBlankReadingStatement` — the same formula with `b` read as
  the model blank; this holds exactly in the degenerate case `c = 0`.
* `StandardAdditionUniquenessStatement` — "two distinct additions suffice":
  the affine line through the two observations is unique.
* `StandardAdditionConcentrationStatement` — the unknown concentration is
  recovered from the fit and the known blank; the division by the sensitivity
  makes this statement conditional on `m ≠ 0`.
* `StandardAdditionZeroResponseStatement` — the extrapolation to zero
  response; again conditional on `m ≠ 0`.
-/

namespace ChemLean.Theories.StandardAddition

/-- Card statement, unconditional core: two distinct additions recover the
slope and the intercept of the calibration line. -/
def StandardAdditionStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity ∧
      twoPointIntercept y₁ x₁ (twoPointSlope y₁ y₂ x₁ x₂) = M.response 0

/-- The card's formula `b = y₁ - m * x₁` with the true sensitivity `m`; the
recovered `b` is the intercept of the response line. -/
def StandardAdditionInterceptFormStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    twoPointIntercept y₁ x₁ M.sensitivity = M.response 0

/-- The card's formula `b = y₁ - m * x₁` with `b` read as the model blank;
this needs the degenerate case `c = 0`. -/
def StandardAdditionBlankReadingStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
    M.unknownConcentration = 0 →
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    twoPointIntercept y₁ x₁ (twoPointSlope y₁ y₂ x₁ x₂) = M.blank

/-- Two distinct additions suffice: the affine line through the two
observations is the unique one, hence the decoder is the exact fit. -/
def StandardAdditionUniquenessStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ) (slope intercept : ℝ),
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    slope * x₁ + intercept = y₁ →
    slope * x₂ + intercept = y₂ →
    slope = M.sensitivity ∧ intercept = M.response 0

/-- The unknown concentration is recovered from the fit and the known blank;
conditional on a nonzero sensitivity. -/
def StandardAdditionConcentrationStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
    M.sensitivity ≠ 0 →
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    recoveredConcentration y₁ y₂ x₁ x₂ M.blank = M.unknownConcentration

/-- Extrapolation to zero response: the fitted line vanishes at
`zeroResponseAddition`, and the unknown concentration follows from it;
conditional on a nonzero sensitivity. -/
def StandardAdditionZeroResponseStatement : Prop :=
  ∀ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
    M.sensitivity ≠ 0 →
    x₁ ≠ x₂ →
    y₁ = M.response x₁ →
    y₂ = M.response x₂ →
    M.response (zeroResponseAddition y₁ y₂ x₁ x₂) = 0 ∧
      M.unknownConcentration =
        -zeroResponseAddition y₁ y₂ x₁ x₂ - M.blank / M.sensitivity

end ChemLean.Theories.StandardAddition
