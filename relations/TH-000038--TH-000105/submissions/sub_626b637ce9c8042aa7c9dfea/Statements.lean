import Definitions

/-!
# ChemRelation — statements

The relation is a `mathematicalCoincidence` at the level of the shared kernel
`AffineResponse`: both central formulas have an exact affine-response form.
The coefficient structure differs (Stern–Volmer fixes intercept `1`, while the
Fano peak fixes slope = intercept = `D²`), so only the response *shape* is
shared, not a full physical or parameter equivalence.
-/

noncomputable section

namespace ChemRelation

open ChemLean.Kernel SternVolmer FANO

/-- Stern–Volmer ratio as a kernel affine response in the concentration `q`
with slope `K_SV = kq/k0` and intercept `1`. -/
def sternVolmerAffineStatement : Prop :=
  ∀ (k0 kq q : ℝ), k0 ≠ 0 →
    SternVolmer.sternVolmerRatio k0 kq q =
      (SternVolmer.sternVolmerResponse k0 kq).response q

/-- Fano peak value at `ε = 1/q` (`q ≠ 0`) as a kernel affine response in the
squared asymmetry parameter `x = q²`, with slope = intercept = `D²`. -/
def fanoPeakAffineStatement : Prop :=
  ∀ (D q : ℝ), q ≠ 0 →
    FANO.profile D q (1 / q) = (fanoPeakResponse D).response (q ^ 2)

/-- The affine representation of the Fano peak also dominates the entire
profile for nonnegative scale `D`. -/
def fanoPeakUpperStatement : Prop :=
  ∀ (D q ε : ℝ), 0 ≤ D →
    FANO.profile D q ε ≤ (fanoPeakResponse D).response (q ^ 2)

/-- Structural coefficient difference: every Fano peak response has
slope = intercept, whereas every Stern–Volmer response has intercept `1`. -/
def coefficientShapeStatement : Prop :=
  (∀ D : ℝ, (fanoPeakResponse D).slope = (fanoPeakResponse D).intercept) ∧
    (∀ k0 kq : ℝ, (SternVolmer.sternVolmerResponse k0 kq).intercept = 1)

/-- No full parameter identification: the Stern–Volmer family contains a
response with slope different from its intercept, while every Fano peak response
has equal slope and intercept. -/
def noFullParameterIdentificationStatement : Prop :=
  ∃ k0 kq : ℝ, k0 ≠ 0 ∧
    (SternVolmer.sternVolmerResponse k0 kq).slope ≠
      (SternVolmer.sternVolmerResponse k0 kq).intercept ∧
    ∀ D : ℝ, (fanoPeakResponse D).slope = (fanoPeakResponse D).intercept

/-- Composite relation result. -/
def ResultStatement : Prop :=
  sternVolmerAffineStatement ∧ fanoPeakAffineStatement ∧ fanoPeakUpperStatement ∧
    coefficientShapeStatement ∧ noFullParameterIdentificationStatement

/-- Non-empty concrete witness at `k0=1, kq=1, D=1, q=1`: both sides lie in the
same affine shape `x ↦ x + 1` and evaluate to `2`; the Fano profile directly
equals its peak value. -/
def witnessStatement : Prop :=
  SternVolmer.sternVolmerRatio 1 1 1 = 2 ∧
  FANO.profile 1 1 1 = 2 ∧
  (SternVolmer.sternVolmerResponse 1 1).slope = 1 ∧
  (fanoPeakResponse 1).slope = 1 ∧
  (SternVolmer.sternVolmerResponse 1 1).response 1 =
    (fanoPeakResponse 1).response (1 ^ 2)

end ChemRelation
