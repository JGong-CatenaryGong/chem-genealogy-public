/-
  Main statements for TH-000231 (AIEOBS): Measurement-Corrected Operational
  Definition of Aggregation-Induced Emission.

  The statements formalize the multiplicative measurement model:
  * the observed signal ratio `I_agg / I_ref`;
  * the equivalence `I_agg > I_ref ↔ Φ_agg > Φ_ref` under calibration
    `g_agg B_agg = g_ref B_ref`;
  * the threshold rule `g_agg B_agg > g_ref B_ref Φ_ref / Φ_agg ⟹ I_agg > I_ref`
    without calibration;
  * the construction of an uncalibrated arrangement with
    `Φ_agg ≤ Φ_ref` yet `I_agg > I_ref`;
  * the label convention for AIE, AIEE and ACQ as observation tags.
-/
import Proofs.Basic

noncomputable section

open Classical

namespace AIEOBS

/-- Observed signal ratio in the card's product form
    `I_agg / I_ref = (g_agg B_agg Φ_agg)/(g_ref B_ref Φ_ref)`. -/
theorem ratio_identity (M : MeasurementModel) :
    signalRatio M =
      (M.g State.agg * M.B State.agg * M.Phi State.agg) /
        (M.g State.ref * M.B State.ref * M.Phi State.ref) :=
  signalRatio_eq M

/-- Under calibration `g_agg B_agg = g_ref B_ref`, the signal ratio equals the
    corrected quantum-yield ratio. -/
theorem calibrated_ratio_identity (M : MeasurementModel) (h : Calibrated M) :
    signalRatio M = M.Phi State.agg / M.Phi State.ref :=
  calibrated_signalRatio_eq_phi_ratio M h

/-- Under calibration `g_agg B_agg = g_ref B_ref`, raw observed enhancement is
    equivalent to intrinsic AIE enhancement: `I_agg > I_ref ↔ Φ_agg > Φ_ref`. -/
theorem calibrated_iff_intrinsic (M : MeasurementModel) (h : Calibrated M) :
    ObservedEnhancement M ↔ IntrinsicAIE M :=
  calibrated_observed_iff_intrinsic M h

/-- Without calibration, any aggregate gain product above the threshold
    `g_ref B_ref Φ_ref / Φ_agg` makes the observed aggregate signal exceed the
    reference signal. -/
theorem uncalibrated_threshold_implies_observed (M : MeasurementModel)
    (h : gain M State.ref * M.Phi State.ref / M.Phi State.agg < gain M State.agg) :
    ObservedEnhancement M :=
  threshold_greater_implies_observed_enhancement M h

/-- Without calibration, for any model with `Φ_agg ≤ Φ_ref`, choosing
    `g_agg B_agg > g_ref B_ref Φ_ref / Φ_agg` produces an uncalibrated model
    with the same corrected yields and reference side but `I_agg > I_ref`,
    while intrinsic AIE enhancement still fails. -/
theorem uncalibrated_inflation (M : MeasurementModel) (hno : ¬ IntrinsicAIE M) :
    ∃ M' : MeasurementModel,
      (∀ s, M'.Phi s = M.Phi s) ∧
      M'.g State.ref = M.g State.ref ∧
      M'.B State.ref = M.B State.ref ∧
      ¬ Calibrated M' ∧ ¬ IntrinsicAIE M' ∧ ObservedEnhancement M' :=
  uncalibrated_recalibration M hno

/-- Selecting the AIE observation label yields the tag `"AIE"`. -/
theorem observation_label_AIE_tag : ObservationLabel.AIE.tag = "AIE" := rfl

/-- Selecting the AIEE observation label yields the tag `"AIEE"`. -/
theorem observation_label_AIEE_tag : ObservationLabel.AIEE.tag = "AIEE" := rfl

/-- Selecting the ACQ observation label yields the tag `"ACQ"`. -/
theorem observation_label_ACQ_tag : ObservationLabel.ACQ.tag = "ACQ" := rfl

/-- The AIE, AIEE and ACQ observation labels are pairwise distinct tags. -/
theorem observation_label_AIE_ne_ACQ : ObservationLabel.AIE ≠ ObservationLabel.ACQ := by
  decide

/-- **Primary theorem.** Measurement-corrected operational content of the
    multiplicative model, bundled for an arbitrary `MeasurementModel`:

    1. `I_agg / I_ref = (g_agg B_agg Φ_agg)/(g_ref B_ref Φ_ref)`.
    2. If `g_agg B_agg = g_ref B_ref`, then `I_agg > I_ref ↔ Φ_agg > Φ_ref`
       and `I_agg / I_ref = Φ_agg / Φ_ref`.
    3. Without calibration, `g_agg B_agg > g_ref B_ref Φ_ref / Φ_agg` implies
       `I_agg > I_ref`.
    4. If `Φ_agg ≤ Φ_ref`, there exists an uncalibrated model with the same
       corrected yields and reference side that realizes `I_agg > I_ref`
       without intrinsic AIE enhancement.

    No universal brightness threshold or chemical mechanism is asserted; AIE,
    AIEE and ACQ remain observation labels. -/
theorem aieobs_main (M : MeasurementModel) :
    signalRatio M =
        (M.g State.agg * M.B State.agg * M.Phi State.agg) /
          (M.g State.ref * M.B State.ref * M.Phi State.ref) ∧
    (Calibrated M →
      (ObservedEnhancement M ↔ IntrinsicAIE M) ∧
      signalRatio M = M.Phi State.agg / M.Phi State.ref) ∧
    (gain M State.ref * M.Phi State.ref / M.Phi State.agg < gain M State.agg →
      ObservedEnhancement M) ∧
    (¬ IntrinsicAIE M →
      ∃ M' : MeasurementModel,
        (∀ s, M'.Phi s = M.Phi s) ∧
        M'.g State.ref = M.g State.ref ∧
        M'.B State.ref = M.B State.ref ∧
        ¬ Calibrated M' ∧ ¬ IntrinsicAIE M' ∧ ObservedEnhancement M') := by
  refine ⟨ratio_identity M, ?_, ?_, ?_⟩
  · intro h
    exact ⟨calibrated_iff_intrinsic M h, calibrated_ratio_identity M h⟩
  · intro h
    exact uncalibrated_threshold_implies_observed M h
  · intro hno
    exact uncalibrated_inflation M hno

end AIEOBS
