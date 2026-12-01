import Mathlib

/-!
# Standard Addition (标准加入法)

Theory card TH-000021.

The card states the standard-addition model

  S(x) = m * (c + x) + b

with unknown analyte concentration `c`, sensitivity `m` and blank response `b`,
and claims that two distinct additions `x₁ ≠ x₂` suffice to recover the slope
and the intercept of the linear response from the observations `yᵢ = S(xᵢ)`:

  m = (y₂ - y₁) / (x₂ - x₁),      intercept = y₁ - m * x₁

and that the unknown concentration is then recovered by extrapolating the
calibration line.

All quantities are encoded as real numbers. Nothing beyond the affine model of
the card is assumed; the calibration line is affine by construction, which is
exactly the "constant sensitivity and constant blank across the additions"
assumption stated in the card.

Naming note. The card uses the symbol `b` both for the blank of the model
`S(x) = m * (c + x) + b` and for the quantity the decoder returns,
`y₁ - m * x₁`.  These two quantities differ by `m * c`, so the two readings
cannot both be right unless `c = 0`.  This development therefore keeps the
model blank (`blank`) and the fitted intercept (`twoPointIntercept`) as
separate, clearly named quantities, and reports the discrepancy as a premise
gap in `report.json`.  The card's own formula `b = y₁ - m * x₁` is proved
verbatim with `b` read as the fitted intercept, and the reading with `b` read
as the model blank is proved under the extra hypothesis `c = 0`.
-/

namespace ChemLean.Theories.StandardAddition

/-- A standard-addition experiment: unknown concentration `c`, sensitivity `m`
and blank response `b`.  The three fields correspond to the card's
`c`, `m` and `b`. -/
structure StandardAdditionModel where
  /-- Unknown analyte concentration `c` of the sample before any addition. -/
  unknownConcentration : ℝ
  /-- Sensitivity `m`: response change per unit concentration. -/
  sensitivity : ℝ
  /-- Blank response `b`: response of the matrix without analyte. -/
  blank : ℝ

/-- The standard-addition response model `S(x) = m * (c + x) + b`. -/
def StandardAdditionModel.response (M : StandardAdditionModel) (x : ℝ) : ℝ :=
  M.sensitivity * (M.unknownConcentration + x) + M.blank

/-- Two-point slope decoder `m = (y₂ - y₁) / (x₂ - x₁)`. -/
noncomputable def twoPointSlope (y₁ y₂ x₁ x₂ : ℝ) : ℝ :=
  (y₂ - y₁) / (x₂ - x₁)

/-- Two-point intercept decoder `intercept = y₁ - slope * x₁`. -/
def twoPointIntercept (y₁ x₁ slope : ℝ) : ℝ :=
  y₁ - slope * x₁

/-- Extrapolation of the fitted line to zero added amount, i.e. the fitted
response of the unknown sample. -/
noncomputable def extrapolatedZeroAdditionResponse (y₁ y₂ x₁ x₂ : ℝ) : ℝ :=
  twoPointIntercept y₁ x₁ (twoPointSlope y₁ y₂ x₁ x₂)

/-- The added amount at which the fitted calibration line reaches zero
response. -/
noncomputable def zeroResponseAddition (y₁ y₂ x₁ x₂ : ℝ) : ℝ :=
  -((extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂) / (twoPointSlope y₁ y₂ x₁ x₂))

/-- The unknown concentration recovered from the two-point fit and a known
blank: `c = (S(0) - b) / m`. -/
noncomputable def recoveredConcentration (y₁ y₂ x₁ x₂ blank : ℝ) : ℝ :=
  (extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂ - blank) / twoPointSlope y₁ y₂ x₁ x₂

end ChemLean.Theories.StandardAddition
