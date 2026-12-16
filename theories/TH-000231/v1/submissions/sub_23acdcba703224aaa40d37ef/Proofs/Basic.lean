/-
  Algebraic lemmas for TH-000231 (AIEOBS): Measurement-Corrected Operational
  Definition of Aggregation-Induced Emission.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
