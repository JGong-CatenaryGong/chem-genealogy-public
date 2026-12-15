/-
  Statements and non-empty concrete witnesses for the formal coincidence
  between TH-000039 (Stokes Shift) and TH-000105 (Fano lineshape).
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-- **Primary relation declaration.** Formal coincidence: for any left
    curvature `lam` and right Fano parameters `D`, `q`, `Γ` with `0 < D`,
    `q ≠ 0`, `0 < Γ`, the left distinguished energy pair (absorption/emission
    energies as functions of the zero–zero offset `e00`) and the right
    distinguished energy pair (Fano maximum/zero locations as functions of the
    resonance energy `E_r`) instantiate the same additive-offset covariance
    schema. Consequently their separations are independent of `e00` and `E_r`
    respectively, with concrete values `2λ` and `Γ/2 * (q + 1/q)`. -/
theorem Result (lam D q Γ : ℝ) (hD : 0 < D) (hq : q ≠ 0) (hΓ : 0 < Γ) :
    ResultStatement lam D q Γ :=
  result lam D q Γ hD hq hΓ

namespace Witness

/-- Non-empty concrete witness: `λ = 1` on the left and
    `D = 1, q = 2, Γ = 4` on the right, all hypotheses satisfied. -/
theorem witness_Result : ResultStatement 1 1 2 4 :=
  Result 1 1 2 4 (by norm_num) (by norm_num) (by norm_num)

/-- Explicit numerical non-triviality checks for the witness on both sides:
    changing the zero–zero energy `e00` from `0` to `5` keeps the Stokes
    separation `2`; changing the resonance energy `E_r` from `1` to `7` keeps
    the Fano zero-to-maximum separation `5`; and the right pair are an actual
    zero and maximum of `FANO.lineShape` with `D = 1, q = 2, Γ = 4`. -/
theorem witness_values :
    pairSeparation (leftPair 1 0) = 2 ∧
    pairSeparation (leftPair 1 5) = 2 ∧
    pairSeparation (rightPair 2 4 1) = 5 ∧
    pairSeparation (rightPair 2 4 7) = 5 ∧
    FANO.lineShape 1 2 4 1 (rightZeroEnergy 2 4 1) = 0 ∧
    FANO.lineShape 1 2 4 1 (rightMaxEnergy 2 4 1) = 1 ^ 2 * (1 + 2 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftPair_separation, StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  · rw [leftPair_separation, StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  · rw [rightPair_separation 2 4 1 (by norm_num)]
    norm_num
  · rw [rightPair_separation 2 4 7 (by norm_num)]
    norm_num
  · exact rightPair_zero_lineShape 1 2 4 (by norm_num) (by norm_num) (by norm_num) 1
  · exact rightPair_max_lineShape 1 2 4 (by norm_num) (by norm_num) (by norm_num) 1

/-- A concrete separation equality check exposing the two offset-invariances
    side by side: both pairs shift by the same amount under a shift of their
    offset parameter, so their separations are unchanged. -/
theorem witness_shifts :
    pairSeparation (leftPair 1 5) - pairSeparation (leftPair 1 0) = 0 ∧
    pairSeparation (rightPair 2 4 7) - pairSeparation (rightPair 2 4 1) = 0 := by
  constructor <;> norm_num [pairSeparation, leftPair, rightPair, rightMaxEnergy,
    rightZeroEnergy, StokesShift.absorptionEnergy, StokesShift.emissionEnergy,
    StokesShift.verticalGap, StokesShift.groundSurface, StokesShift.excitedSurface]

/-- Compatibility boundary / exclusion point (separation values): the two
    separations are not asserted to be equal. At `λ = 1` the left separation is
    `2`, while at `D = 1, q = 2, Γ = 4` the right separation is `5`; hence the
    formal coincidence does not imply equality of the two separation values,
    ruling out a strengthening to result equivalence without an additional
    parameter-matching premise. -/
theorem boundary_separations_need_not_agree :
    pairSeparation (leftPair 1 0) = 2 ∧
    pairSeparation (rightPair 2 4 1) = 5 ∧
    pairSeparation (leftPair 1 0) ≠ pairSeparation (rightPair 2 4 1) := by
  have hL : pairSeparation (leftPair 1 0) = 2 := by
    rw [leftPair_separation, StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  have hR : pairSeparation (rightPair 2 4 1) = 5 := by
    rw [rightPair_separation 2 4 1 (by norm_num)]
    norm_num
  exact ⟨hL, hR, by rw [hL, hR]; norm_num⟩

/-- Compatibility boundary / exclusion point (`q = 0`): the right maximum
    location formula requires `q ≠ 0`. At `q = 0` the formal location
    `rightMaxEnergy` collapses to `E_r`, where `lineShape` vanishes instead of
    attaining `D^2`, so the maximum-location component of the bridge premise is
    genuinely conditional on `q ≠ 0`. -/
theorem boundary_q_zero_max_fails :
    FANO.lineShape 1 0 4 0 (rightMaxEnergy 0 4 0) ≠ 1 ^ 2 * (1 + 0 ^ 2) := by
  norm_num [rightMaxEnergy, FANO.lineShape, FANO.reducedEnergy, FANO.profile]

/-- Concrete positivity check on the left: with `λ = 1 > 0` the accepted left
    interface theorem `StokesShift.stokes_shift_pos` gives a strictly positive
    Stokes shift, consistent with the left card hypothesis `λ > 0`. -/
theorem witness_positive_shift : 0 < StokesShift.stokesShift 1 0 :=
  StokesShift.stokes_shift_pos 1 0 (by norm_num)

end Witness

end ChemRelation
