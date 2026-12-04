/-
  Stokes Shift (TH-000039) — proposition-level statements.

  The abbreviations below package the Theory Card's claims in Prop form so that
  they can be consumed by later relation analysis without unfolding the model.
  All proofs live in `Proofs.lean`; nothing here is axiomatic.
-/
import Definitions

namespace StokesShift

/-- First card claim: for two equal-curvature harmonic surfaces the Stokes
    shift equals $2\lambda$, for every value of the zero–zero energy. -/
abbrev ShiftEqualsTwoLambdaStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * lam

/-- Second card claim (independence of the zero–zero energy): the shift is the
    same for any two values of `e00` at fixed curvature. -/
abbrev ShiftIndependentOfZeroZeroStatement : Prop :=
  ∀ (lam e00₁ e00₂ : ℝ), stokesShift lam e00₁ = stokesShift lam e00₂

/-- Third card claim: the shift equals twice the reorganisation energy of the
    declared model. -/
abbrev TwiceReorganizationStatement : Prop :=
  ∀ (lam e00 : ℝ), stokesShift lam e00 = 2 * reorganizationEnergy lam e00

/-- Positivity of the shift under the card's hypothesis `λ > 0`; this makes the
    card's hypotheses load-bearing in the main statement. -/
abbrev ShiftPositivityStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam → 0 < stokesShift lam e00

/-- **Card-level statement**: conjunction of the three algebraic claims and
    the strict positivity consequence, all under the explicit card hypothesis
    `0 < lam`.  Proved as `StokesShift.stokes_shift_theorem`. -/
abbrev StokesShiftStatement : Prop :=
  ∀ (lam e00 : ℝ), 0 < lam →
    stokesShift lam e00 = 2 * lam ∧
    (∀ e00' : ℝ, stokesShift lam e00' = stokesShift lam e00) ∧
    stokesShift lam e00 = 2 * reorganizationEnergy lam e00 ∧
    0 < stokesShift lam e00

/-- Interface statement for the general offset-invariance lemma: adding a
    constant to the upper surface of an arbitrary two-surface model leaves the
    two-point shift unchanged. -/
abbrev OffsetInvarianceStatement : Prop :=
  ∀ (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ),
    genericShift S0 (fun q => S1 q + c) qAbs qEm = genericShift S0 S1 qAbs qEm

end StokesShift
