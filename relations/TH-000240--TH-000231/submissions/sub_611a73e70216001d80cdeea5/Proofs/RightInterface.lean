import ChemLean.Kernel.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Interface copy of TH-000231 (version 1) — right
Source theory: Measurement-Corrected Operational Definition of Aggregation-Induced Emission / 测量校正的聚集诱导发光操作定义
Accepted submission: `sub_23acdcba703224aaa40d37ef`; repo path: `theories/TH-000231/v1/submissions/sub_23acdcba703224aaa40d37ef`; repo commit: `0626b0e09c997a40e1810979eef8347c6f5958a3`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/

/-! ### Copied verbatim from `Definitions.lean` -/

/-
  Definitions for TH-000231 (AIEOBS): Measurement-Corrected Operational
  Definition of Aggregation-Induced Emission.

  Multiplicative measurement model for the two acquisition states `ref` and
  `agg`:
    B_s > 0        absorbed excitation photons during a matched acquisition,
    Phi_s ∈ (0,1)  emitted photons per absorbed photon (corrected quantum yield),
    g_s > 0        joint transmission, collection and detection factor,
    I_s = g_s B_s Phi_s  observed detector signal.

  Scattering, inner-filter, reabsorption and geometry effects enter only
  through the positive multiplicative factor `g_s`; they are recorded as
  explicit channel factors in `jointFactor`.
-/

noncomputable section

namespace AIEOBS

/-- Acquisition state: reference state `ref` and aggregated state `agg`. -/
inductive State where
  | ref
  | agg
  deriving DecidableEq, Repr

/-- Joint transmission, collection and detection factor written as an explicit
    product of positive channel factors. The named slots for scattering,
    inner-filter, reabsorption and geometry record that these effects enter the
    measurement model only through `g_s` as an explicit multiplicative
    idealization. -/
noncomputable def jointFactor (transmission collection detection scattering
    innerFilter reabsorption geometry : ℝ) : ℝ :=
  transmission * collection * detection * scattering * innerFilter * reabsorption *
    geometry

/-- Data of the measurement model for matched acquisitions of the two states.
    `B s > 0` is the number of absorbed excitation photons, `Phi s ∈ (0,1)` is
    the corrected photoluminescence quantum yield (emitted photons per absorbed
    photon), and `g s > 0` is the joint transmission, collection and detection
    factor. -/
structure MeasurementModel where
  B : State → ℝ
  Phi : State → ℝ
  g : State → ℝ
  B_pos : ∀ s, 0 < B s
  Phi_pos : ∀ s, 0 < Phi s
  Phi_lt_one : ∀ s, Phi s < 1
  g_pos : ∀ s, 0 < g s

/-- Combined gain product `G_s = g_s B_s`, combining absorbed excitation
    photons with transmission, collection and detection. -/
noncomputable def gain (M : MeasurementModel) (s : State) : ℝ :=
  M.g s * M.B s

/-- Observed detector signal `I_s = g_s B_s Phi_s`. -/
noncomputable def observedSignal (M : MeasurementModel) (s : State) : ℝ :=
  M.g s * M.B s * M.Phi s

/-- Observed signal ratio `I_agg / I_ref`. -/
noncomputable def signalRatio (M : MeasurementModel) : ℝ :=
  observedSignal M State.agg / observedSignal M State.ref

/-- Calibration condition `g_agg B_agg = g_ref B_ref`, i.e.
    `G_agg = G_ref`. -/
def Calibrated (M : MeasurementModel) : Prop :=
  gain M State.agg = gain M State.ref

/-- Intrinsic AIE enhancement in the corrected quantum-yield model:
    `Phi_agg > Phi_ref`. -/
def IntrinsicAIE (M : MeasurementModel) : Prop :=
  M.Phi State.ref < M.Phi State.agg

/-- Raw observed enhancement: `I_agg > I_ref`. -/
def ObservedEnhancement (M : MeasurementModel) : Prop :=
  observedSignal M State.ref < observedSignal M State.agg

/-- Observation labels AIE, AIEE and ACQ are explicit tags in this measurement
    model; no chemical mechanism is attached to them. -/
inductive ObservationLabel where
  | AIE
  | AIEE
  | ACQ
  deriving DecidableEq, Repr

namespace ObservationLabel

/-- String tag associated with each observation label. -/
def tag : ObservationLabel → String
  | AIE => "AIE"
  | AIEE => "AIEE"
  | ACQ => "ACQ"

end ObservationLabel

/-- Unit and reference-state convention for the measurement model, reusing the
    kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def aieobsConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "B_s, Φ_s, g_s, I_s"
  unit := "B_s is an absorbed-photon count per matched acquisition; Φ_s is dimensionless photons emitted per photon absorbed with 0 < Φ_s < 1; g_s is a dimensionless joint transmission-collection-detection factor; I_s = g_s B_s Φ_s is a detector signal in common units for both states"
  reference := "paired ref and agg states under matched acquisition; calibration means g_agg B_agg = g_ref B_ref; no thermodynamic standard state is introduced"

end AIEOBS

/-! ### Copied verbatim from `Proofs/Basic.lean` -/

/-
  Algebraic lemmas for TH-000231 (AIEOBS): Measurement-Corrected Operational
  Definition of Aggregation-Induced Emission.
-/

noncomputable section

open Classical

namespace AIEOBS

/-- The explicit multiplicative product of positive channel factors is
    positive. -/
lemma jointFactor_pos {transmission collection detection scattering innerFilter
    reabsorption geometry : ℝ}
    (h1 : 0 < transmission) (h2 : 0 < collection) (h3 : 0 < detection)
    (h4 : 0 < scattering) (h5 : 0 < innerFilter) (h6 : 0 < reabsorption)
    (h7 : 0 < geometry) :
    0 < jointFactor transmission collection detection scattering innerFilter
      reabsorption geometry := by
  unfold jointFactor
  positivity

/-- The combined gain product `G_s = g_s B_s` is positive. -/
lemma gain_pos (M : MeasurementModel) (s : State) : 0 < gain M s :=
  mul_pos (M.g_pos s) (M.B_pos s)

/-- The observed signal `I_s = g_s B_s Phi_s` is positive. -/
lemma observedSignal_pos (M : MeasurementModel) (s : State) :
    0 < observedSignal M s := by
  unfold observedSignal
  exact mul_pos (mul_pos (M.g_pos s) (M.B_pos s)) (M.Phi_pos s)

/-- The observed signal is the gain product times the corrected quantum
    yield, `I_s = G_s Φ_s`. -/
lemma observedSignal_eq_gain (M : MeasurementModel) (s : State) :
    observedSignal M s = gain M s * M.Phi s := rfl

/-- The observed signal ratio in terms of the card's product formula. -/
lemma signalRatio_eq (M : MeasurementModel) :
    signalRatio M =
      (M.g State.agg * M.B State.agg * M.Phi State.agg) /
        (M.g State.ref * M.B State.ref * M.Phi State.ref) := rfl

/-- The signal ratio in terms of combined gain products. -/
lemma signalRatio_eq_gain (M : MeasurementModel) :
    signalRatio M =
      (gain M State.agg * M.Phi State.agg) /
        (gain M State.ref * M.Phi State.ref) := rfl

/-- Under matched calibration `g_agg B_agg = g_ref B_ref`, the observed signal
    ratio reduces to the corrected quantum-yield ratio. -/
lemma calibrated_signalRatio_eq_phi_ratio (M : MeasurementModel)
    (h : Calibrated M) :
    signalRatio M = M.Phi State.agg / M.Phi State.ref := by
  rw [signalRatio_eq_gain]
  rw [show gain M State.agg = gain M State.ref from h]
  exact mul_div_mul_left (M.Phi State.agg) (M.Phi State.ref)
    (gain_pos M State.ref).ne'

/-- Under matched calibration, raw observed enhancement is equivalent to
    intrinsic AIE enhancement. -/
lemma calibrated_observed_iff_intrinsic (M : MeasurementModel)
    (h : Calibrated M) :
    ObservedEnhancement M ↔ IntrinsicAIE M := by
  change gain M State.ref * M.Phi State.ref < gain M State.agg * M.Phi State.agg ↔
    M.Phi State.ref < M.Phi State.agg
  rw [show gain M State.agg = gain M State.ref from h]
  exact mul_lt_mul_iff_right₀ (gain_pos M State.ref)

/-- Arithmetic threshold rule: if the chosen aggregate product `g_agg B_agg`
    exceeds `g_ref B_ref Φ_ref / Φ_agg`, then the observed aggregate signal
    exceeds the reference signal. -/
lemma threshold_mul_gt {gRef BRef PhiRef PhiAgg gAgg BAgg : ℝ}
    (hPhiAgg : 0 < PhiAgg)
    (h : gRef * BRef * PhiRef / PhiAgg < gAgg * BAgg) :
    gRef * BRef * PhiRef < gAgg * BAgg * PhiAgg := by
  have hmul := mul_lt_mul_of_pos_right h hPhiAgg
  have hleft : (gRef * BRef * PhiRef / PhiAgg) * PhiAgg = gRef * BRef * PhiRef :=
    div_mul_cancel₀ (gRef * BRef * PhiRef) (ne_of_gt hPhiAgg)
  rw [hleft] at hmul
  exact hmul

/-- In any model, the threshold condition
    `g_ref B_ref Φ_ref / Φ_agg < g_agg B_agg` forces observed enhancement
    `I_agg > I_ref`. -/
lemma threshold_greater_implies_observed_enhancement (M : MeasurementModel)
    (h : gain M State.ref * M.Phi State.ref / M.Phi State.agg < gain M State.agg) :
    ObservedEnhancement M := by
  have hgt : gain M State.ref * M.Phi State.ref < gain M State.agg * M.Phi State.agg :=
    threshold_mul_gt (M.Phi_pos State.agg) h
  simpa [ObservedEnhancement, observedSignal, gain] using hgt

/-- Without calibration, any model whose corrected yield fails to increase
    (`Phi_agg ≤ Phi_ref`) admits a modified measurement arrangement with the
    same corrected yields and reference side, but an aggregate gain product
    chosen above the threshold
    `g_ref B_ref Φ_ref / Φ_agg`, yielding observed enhancement without
    intrinsic AIE enhancement. -/
lemma uncalibrated_recalibration (M : MeasurementModel)
    (hno : ¬ IntrinsicAIE M) :
    ∃ M' : MeasurementModel,
      (∀ s, M'.Phi s = M.Phi s) ∧
      M'.g State.ref = M.g State.ref ∧
      M'.B State.ref = M.B State.ref ∧
      ¬ Calibrated M' ∧ ¬ IntrinsicAIE M' ∧ ObservedEnhancement M' := by
  have hAggLe : M.Phi State.agg ≤ M.Phi State.ref := le_of_not_gt hno
  have hPhiAggPos : 0 < M.Phi State.agg := M.Phi_pos State.agg
  have hRefPos : 0 < gain M State.ref := gain_pos M State.ref
  let T : ℝ := gain M State.ref * M.Phi State.ref / M.Phi State.agg
  have hT_ge : gain M State.ref ≤ T := by
    have hratio : 1 ≤ M.Phi State.ref / M.Phi State.agg :=
      (one_le_div hPhiAggPos).mpr hAggLe
    calc gain M State.ref = gain M State.ref * 1 := (mul_one _).symm
      _ ≤ gain M State.ref * (M.Phi State.ref / M.Phi State.agg) :=
          mul_le_mul_of_nonneg_left hratio (le_of_lt hRefPos)
      _ = T := by
          unfold T
          rw [mul_div_assoc]
  have hT_pos : 0 < T := lt_of_lt_of_le hRefPos hT_ge
  let gAgg : ℝ := T + 1
  have hgAgg_pos : 0 < gAgg := by
    unfold gAgg
    linarith
  let M' : MeasurementModel :=
    { B := fun s => match s with
        | State.ref => M.B State.ref
        | State.agg => 1
      Phi := fun s => M.Phi s
      g := fun s => match s with
        | State.ref => M.g State.ref
        | State.agg => gAgg
      B_pos := by
        intro s
        cases s with
        | ref => exact M.B_pos State.ref
        | agg => norm_num
      Phi_pos := M.Phi_pos
      Phi_lt_one := M.Phi_lt_one
      g_pos := by
        intro s
        cases s with
        | ref => exact M.g_pos State.ref
        | agg => exact hgAgg_pos }
  have hTPhi : T * M.Phi State.agg = gain M State.ref * M.Phi State.ref := by
    unfold T
    exact div_mul_cancel₀ (gain M State.ref * M.Phi State.ref) hPhiAggPos.ne'
  have hObs : ObservedEnhancement M' := by
    change observedSignal M' State.ref < observedSignal M' State.agg
    have hleft : observedSignal M' State.ref = T * M.Phi State.agg := by
      have h1 : observedSignal M' State.ref = gain M State.ref * M.Phi State.ref := by
        simp [observedSignal, gain, M']
      rw [h1, ← hTPhi]
    have hright : observedSignal M' State.agg = gAgg * M.Phi State.agg := by
      simp [observedSignal, M']
    rw [hleft, hright]
    have hstep : T < T + 1 := by linarith
    have hmul := mul_lt_mul_of_pos_right hstep hPhiAggPos
    simpa [gAgg] using hmul
  have hno' : ¬ IntrinsicAIE M' := by
    intro hI
    exact hno hI
  have hNotCal : ¬ Calibrated M' := by
    intro hCal
    have hEq : T + 1 = gain M State.ref := by
      simpa [Calibrated, gain, M'] using hCal
    linarith
  refine ⟨M', ?_, rfl, rfl, hNotCal, hno', hObs⟩
  intro s
  rfl

end AIEOBS

/-! ### Copied verbatim from `Statements.lean` -/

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

/-! ### Copied verbatim from `Proofs/Witness.lean` -/

/-
  Concrete non-vacuity and nontriviality witnesses for TH-000231 (AIEOBS).
-/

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

