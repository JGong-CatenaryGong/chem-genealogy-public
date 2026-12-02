/-
  TH-000021 -- Standard Addition (SA)
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  The Theory Card states the linear standard-addition response
      S(x) = m (c + x) + b
  with unknown concentration c, sensitivity m, blank b, and added amount x.
  We reuse the shared kernel `ChemLean.Kernel.AffineResponse`, whose response
  is `slope * t + intercept`, by instantiating it at the total concentration
  t = c + x.  Thus `slope` is the card's m and `intercept` is the card's b.

  No new physical bridge premise is introduced: every extra hypothesis needed
  by a conclusion (nonzero sensitivity, separately known blank) is an explicit
  theorem argument and is reported in report.json `premise_gaps`.
-/
import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section

namespace StandardAddition

/-- Total analyte concentration seen by the detector: the unknown concentration
    `c` plus the added amount `x`. Both are bare reals, as in the card. -/
def totalConcentration (c x : ℝ) : ℝ := c + x

/-- Standard-addition response `S(x) = m(c+x)+b`, obtained by evaluating the
    shared-kernel affine response at `totalConcentration c x`. -/
def responseUnderAddition (M : ChemLean.Kernel.AffineResponse) (c x : ℝ) : ℝ :=
  M.response (totalConcentration c x)

/-- Two-point slope decoder: `(y₂ - y₁) / (x₂ - x₁)`. -/
def decodeSlope (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (y₂ - y₁) / (x₂ - x₁)

/-- The card's second decoder output `b = y₁ - m*x₁`.  Its value is proved in
    Proofs.lean to be the response at zero addition, i.e. `m*c + b_blank`;
    this naming distinction is recorded as a premise gap. -/
def decodeIntercept (m x₁ y₁ : ℝ) : ℝ := y₁ - m * x₁

/-- Added amount at which an affine line of slope `m` and zero-addition
    response `β` extrapolates to zero response: `x₀ = -β/m`. -/
def zeroResponseAddition (m β : ℝ) : ℝ := -β / m

end StandardAddition
