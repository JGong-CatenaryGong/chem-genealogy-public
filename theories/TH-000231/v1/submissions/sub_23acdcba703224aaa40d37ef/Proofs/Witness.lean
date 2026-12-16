/-
  Concrete non-vacuity and nontriviality witnesses for TH-000231 (AIEOBS).
-/
import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Classical

namespace AIEOBS

/-- Calibrated witness model: `g_ref B_ref = 2 * 1 = 2 = 1 * 2 = g_agg B_agg`,
    with corrected yields `Φ_ref = 1/4 < 1/2 = Φ_agg`. Then
    `I_ref = 1/2 < 1 = I_agg`, so observed and intrinsic enhancements agree. -/
noncomputable def witnessCalibratedModel : MeasurementModel where
  B := fun s => match s with
    | State.ref => 1
    | State.agg => 2
  Phi := fun s => match s with
    | State.ref => 1 / 4
    | State.agg => 1 / 2
  g := fun s => match s with
    | State.ref => 2
    | State.agg => 1
  B_pos := by intro s; cases s <;> norm_num
  Phi_pos := by intro s; cases s <;> norm_num
  Phi_lt_one := by intro s; cases s <;> norm_num
  g_pos := by intro s; cases s <;> norm_num

/-- Uncalibrated witness model: `g_ref B_ref = 1 * 1 = 1`, while
    `g_agg B_agg = 3 * 1 = 3 > 2 = 1 * 1 * (1/2)/(1/4) = g_ref B_ref Φ_ref/Φ_agg`.
    Corrected yields satisfy `Φ_agg = 1/4 ≤ 1/2 = Φ_ref` (no intrinsic AIE),
    yet `I_agg = 3/4 > 1/2 = I_ref`. -/
noncomputable def witnessUncalibratedModel : MeasurementModel where
  B := fun _ => 1
  Phi := fun s => match s with
    | State.ref => 1 / 2
    | State.agg => 1 / 4
  g := fun s => match s with
    | State.ref => 1
    | State.agg => 3
  B_pos := by intro s; norm_num
  Phi_pos := by intro s; cases s <;> norm_num
  Phi_lt_one := by intro s; cases s <;> norm_num
  g_pos := by intro s; cases s <;> norm_num

lemma witness_calibrated_calibrated : Calibrated witnessCalibratedModel := by
  unfold Calibrated gain
  norm_num [witnessCalibratedModel]

lemma witness_calibrated_intrinsic : IntrinsicAIE witnessCalibratedModel := by
  unfold IntrinsicAIE
  norm_num [witnessCalibratedModel]

lemma witness_calibrated_observed : ObservedEnhancement witnessCalibratedModel := by
  unfold ObservedEnhancement observedSignal
  norm_num [witnessCalibratedModel]

lemma witness_calibrated_ratio :
    signalRatio witnessCalibratedModel = 2 := by
  unfold signalRatio observedSignal
  norm_num [witnessCalibratedModel]

lemma witness_calibrated_ref_signal :
    observedSignal witnessCalibratedModel State.ref = 1 / 2 := by
  unfold observedSignal
  norm_num [witnessCalibratedModel]

lemma witness_calibrated_agg_signal :
    observedSignal witnessCalibratedModel State.agg = 1 := by
  unfold observedSignal
  norm_num [witnessCalibratedModel]

lemma witness_uncalibrated_not_intrinsic :
    ¬ IntrinsicAIE witnessUncalibratedModel := by
  unfold IntrinsicAIE
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_not_calibrated :
    ¬ Calibrated witnessUncalibratedModel := by
  unfold Calibrated gain
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_observed :
    ObservedEnhancement witnessUncalibratedModel := by
  unfold ObservedEnhancement observedSignal
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_ref_signal :
    observedSignal witnessUncalibratedModel State.ref = 1 / 2 := by
  unfold observedSignal
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_agg_signal :
    observedSignal witnessUncalibratedModel State.agg = 3 / 4 := by
  unfold observedSignal
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_threshold_value :
    gain witnessUncalibratedModel State.ref * witnessUncalibratedModel.Phi State.ref /
        witnessUncalibratedModel.Phi State.agg = 2 := by
  unfold gain
  norm_num [witnessUncalibratedModel]

lemma witness_uncalibrated_threshold_lt_gain :
    gain witnessUncalibratedModel State.ref * witnessUncalibratedModel.Phi State.ref /
        witnessUncalibratedModel.Phi State.agg <
      gain witnessUncalibratedModel State.agg := by
  unfold gain
  norm_num [witnessUncalibratedModel]

lemma witness_jointFactor_value :
    jointFactor 2 3 4 1 1 1 1 = 24 := by
  unfold jointFactor
  norm_num

lemma witness_jointFactor_positive :
    0 < jointFactor 2 3 4 1 1 1 1 := by
  unfold jointFactor
  norm_num

lemma witness_observation_labels :
    ObservationLabel.AIE.tag = "AIE" ∧
    ObservationLabel.AIEE.tag = "AIEE" ∧
    ObservationLabel.ACQ.tag = "ACQ" := by
  decide

end AIEOBS
