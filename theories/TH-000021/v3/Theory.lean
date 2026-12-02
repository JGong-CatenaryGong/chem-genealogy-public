/-
  Theory.lean -- entry point for TH-000021 (Standard Addition).
  Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0.
-/
import Definitions
import Statements
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace StandardAddition

theorem slopeRecoveryStatement : SlopeRecoveryStatement := by
  intro M c x₁ x₂ h
  exact slope_recovery M c x₁ x₂ h

theorem cardInterceptRecoveryStatement : CardInterceptRecoveryStatement := by
  intro M c x₁ x₂ h
  exact card_intercept_recovery M c x₁ x₂ h

theorem calibrationLineStatement : CalibrationLineStatement := by
  intro M c x₁ x₂ h
  exact calibration_line_agrees M c x₁ x₂ h

theorem zeroResponseExtrapolationStatement : ZeroResponseExtrapolationStatement := by
  intro M hm c
  exact zero_response_of_extrapolated_addition M hm c

theorem concentrationRecoveryStatement : ConcentrationRecoveryStatement := by
  intro M hm c x₀ hzero
  exact concentration_eq_of_zero_response M hm c x₀ hzero

theorem nontrivialityStatement : NontrivialityStatement := nontrivial_witness

/-- Primary result: the card's two-point standard-addition decoder, the
    calibration-line agreement, the zero-response extrapolation, the
    concentration recovery, and a non-vacuous witness. -/
theorem two_point_recovery :
    SlopeRecoveryStatement ∧ CardInterceptRecoveryStatement ∧
      CalibrationLineStatement ∧ ZeroResponseExtrapolationStatement ∧
      ConcentrationRecoveryStatement ∧ NontrivialityStatement := by
  exact ⟨slopeRecoveryStatement, cardInterceptRecoveryStatement,
    calibrationLineStatement, zeroResponseExtrapolationStatement,
    concentrationRecoveryStatement, nontrivialityStatement⟩

end StandardAddition
