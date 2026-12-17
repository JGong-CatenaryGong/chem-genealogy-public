/-
  Relation artifact — main declaration, boundary lemmas and concrete witness.

  Main declaration: `ChemRelation.Result`, a conditional composition of the
  left theory's calibrated measurement criterion with the right theory's
  photon-counting quantum yield, through the explicit bridge B1 of
  `Definitions.lean`.

  Boundary lemmas record where the relation stops: the left upper bound
  `Φ < 1` excludes the right boundary `knr = 0` (where `Φ = 1`); the left
  measurement fields `B`, `g`, `I` have no counterpart in the right theory;
  and the left uncalibrated inflation is invisible to the right theory, so the
  right theory cannot certify calibration or observed enhancement.

  Concrete non-empty witness: `ChemRelation.witnessModel`,
  `ChemRelation.witnessRealization`, `ChemRelation.witness_composition`.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-! ## Main result -/

/-- **Main result: conditional composition.**

Let `M : AIEOBS.MeasurementModel` be the left measurement model and let
`R : ChemRelation.RateRealization M` be a bridge realization: each acquisition
state `ref`, `agg` is a single homogeneous prompt emitting state of TH-000232
with a photon-counting yield equal to `M.Phi s`.  Assume the left calibration
condition `hcal : AIEOBS.Calibrated M`.

Then:

1. `M.Phi s = kr_s / (kr_s + knr_s)` for both states (right yield formula);
2. `M.Phi s = kr_s τ_s` for both states (right `kr·τ` yield formula);
3. under calibration, the left observed signal ratio equals the ratio of the
   two right photon-counting yields;
4. under calibration, left observed enhancement is equivalent to the
   right-theory rate-ratio comparison `kr_ref/(kr_ref+knr_ref) <
   kr_agg/(kr_agg+knr_agg)`;
5. under calibration, it is equivalently `kr_ref τ_ref < kr_agg τ_agg`;
6. the left bound `Φ_s < 1` forces `knr_s > 0` for both states;
7. if the two realizing states additionally share the total decay rate
   `kr + knr`, then left observed enhancement is equivalent to
   `kr_ref < kr_agg`.

Every bridge premise is an explicit argument: no aggregation mechanism, no
measurement geometry, no chemical brightness threshold and no multiexponential
or delayed-emission kinetics is smuggled in. -/
theorem Result {M : AIEOBS.MeasurementModel} (R : RateRealization M)
    (hcal : AIEOBS.Calibrated M) :
    (∀ s, M.Phi s = (R.state s).rateRatio) ∧
    (∀ s, M.Phi s = (R.state s).rateMulLifetime) ∧
    (AIEOBS.signalRatio M =
      (R.state AIEOBS.State.agg).yield / (R.state AIEOBS.State.ref).yield) ∧
    (AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.ref).rateRatio <
        (R.state AIEOBS.State.agg).rateRatio) ∧
    (AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.ref).rateMulLifetime <
        (R.state AIEOBS.State.agg).rateMulLifetime) ∧
    (∀ s, 0 < (R.state s).knr) ∧
    (((R.state AIEOBS.State.ref).kr + (R.state AIEOBS.State.ref).knr =
        (R.state AIEOBS.State.agg).kr + (R.state AIEOBS.State.agg).knr) →
      (AIEOBS.ObservedEnhancement M ↔
        (R.state AIEOBS.State.ref).kr < (R.state AIEOBS.State.agg).kr)) := by
  refine ⟨phi_eq_rateRatio R, phi_eq_rate_mul_lifetime R,
    calibrated_signalRatio_eq_yieldRatio R hcal,
    calibrated_iff_rateRatio R hcal, calibrated_iff_rate_mul_lifetime R hcal,
    RateRealization.knr_pos R, ?_⟩
  intro htot
  exact calibrated_iff_radiativeRate_of_equalTotal R hcal htot

/-! ## Compatibility boundary: the `knr = 0` point of the right theory -/

/-- **Boundary lemma.**  In the right theory the boundary value `knr = 0`
gives `Φ = 1`.  The left model class requires `Φ < 1`, so this boundary point
cannot occur in any `RateRealization`.  Hence the assumption intersection is
conditional: the two theories meet on `knr > 0`, not on all of the right
theory's `knr ≥ 0` domain. -/
theorem boundary_knr_zero_excluded {N0 kr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) :
    PHOTONQY.quantumYield N0 kr 0 = 1 ∧
      ¬ (PHOTONQY.quantumYield N0 kr 0 < 1) :=
  ⟨yield_one_of_knr_zero hN0 hkr, yield_one_not_left_admissible hN0 hkr⟩

/-- The left lower bound is automatic under the bridge; the upper bound is the
real restriction and is equivalent to `knr > 0`. -/
theorem bridge_boundary_equivalence {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (s : AIEOBS.State) :
    0 < M.Phi s ∧ (M.Phi s < 1 ↔ 0 < (R.state s).knr) := by
  refine ⟨R.phi_pos s, ?_⟩
  rw [R.yield_eq s]
  exact (R.state s).yield_lt_one_iff_knr_pos

/-! ## What the right theory cannot see -/

/-- **Distinguishability boundary.**  The only left quantity visible to the
right theory is `Phi`; the measurement fields `B`, `g`, `I` have no
counterpart.  Consequently the left uncalibrated inflation can change observed
enhancement while preserving every right-theoretic rate. -/
theorem right_theory_blind_to_uncalibrated_measurement {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hno : ¬ AIEOBS.IntrinsicAIE M) :
    ∃ M' : AIEOBS.MeasurementModel,
      (∀ s, M'.Phi s = M.Phi s) ∧
      ¬ AIEOBS.Calibrated M' ∧
      ¬ AIEOBS.IntrinsicAIE M' ∧
      AIEOBS.ObservedEnhancement M' ∧
      ∃ R' : RateRealization M',
        (∀ s,
          (R'.state s).N0 = (R.state s).N0 ∧
          (R'.state s).kr = (R.state s).kr ∧
          (R'.state s).knr = (R.state s).knr) := by
  obtain ⟨M', R', hPhi, hNotCal, hNoAIE, hObs, hRates⟩ :=
    uncalibrated_inflation_invisible_to_right R hno
  exact ⟨M', hPhi, hNotCal, hNoAIE, hObs, R', hRates⟩

/-! ## Concrete non-empty witness -/

/-- The witness rates: for the reference state `kr = 2`, `knr = 2`
(yield `1/2`, total rate `4`); for the aggregate state `kr = 3`, `knr = 1`
(yield `3/4`, total rate `4`).  Both states have the same total decay rate
`4`, and `Φ_ref = 1/2 < 3/4 = Φ_agg`. -/
noncomputable def witnessPrompt (s : AIEOBS.State) : PromptState :=
  match s with
  | AIEOBS.State.ref =>
      { N0 := 2, kr := 2, knr := 2,
        N0_pos := by norm_num, kr_pos := by norm_num, knr_nonneg := by norm_num }
  | AIEOBS.State.agg =>
      { N0 := 1, kr := 3, knr := 1,
        N0_pos := by norm_num, kr_pos := by norm_num, knr_nonneg := by norm_num }

/-- Witness measurement model: calibrated (`g_ref B_ref = 1·2 = 2 = 2·1 =
g_agg B_agg`) with corrected yields `Φ_ref = 1/2`, `Φ_agg = 3/4`. -/
noncomputable def witnessModel : AIEOBS.MeasurementModel where
  B := fun s => match s with
    | AIEOBS.State.ref => 2
    | AIEOBS.State.agg => 1
  Phi := fun s => (witnessPrompt s).rateRatio
  g := fun s => match s with
    | AIEOBS.State.ref => 1
    | AIEOBS.State.agg => 2
  B_pos := by intro s; cases s <;> norm_num
  Phi_pos := by
    intro s
    cases s <;> norm_num [witnessPrompt, PromptState.rateRatio]
  Phi_lt_one := by
    intro s
    cases s <;> norm_num [witnessPrompt, PromptState.rateRatio]
  g_pos := by intro s; cases s <;> norm_num

/-- The witness rate realization: both left states are realized by the prompt
states of `witnessPrompt`, and the yield bridge holds by
`PromptState.yield_eq_rateRatio`. -/
noncomputable def witnessRealization : RateRealization witnessModel where
  state := witnessPrompt
  yield_eq := fun s =>
    (PromptState.yield_eq_rateRatio (witnessPrompt s)).symm

/-- The witness also satisfies the optional count bridge B2: the left absorbed
photon counts (`B_ref = 2`, `B_agg = 1`) equal the initial populations of the
realizing prompt states. -/
theorem witnessCountBridge : CountBridge witnessModel witnessRealization := by
  constructor
  intro s
  cases s <;> rfl

theorem witness_calibrated : AIEOBS.Calibrated witnessModel := by
  unfold AIEOBS.Calibrated AIEOBS.gain witnessModel
  norm_num

theorem witness_intrinsic : AIEOBS.IntrinsicAIE witnessModel := by
  unfold AIEOBS.IntrinsicAIE witnessModel
  norm_num [witnessPrompt, PromptState.rateRatio]

theorem witness_observed : AIEOBS.ObservedEnhancement witnessModel := by
  unfold AIEOBS.ObservedEnhancement AIEOBS.observedSignal witnessModel
  norm_num [witnessPrompt, PromptState.rateRatio]

/-- Numeric values: the witness has `Φ_ref = 1/2`, `Φ_agg = 3/4`,
`kr_ref = 2`, `kr_agg = 3`, `knr_ref = 2`, `knr_agg = 1`; both total rates
are `4`. -/
theorem witness_values :
    witnessModel.Phi AIEOBS.State.ref = (1 : ℝ) / 2 ∧
    witnessModel.Phi AIEOBS.State.agg = (3 : ℝ) / 4 ∧
    (witnessPrompt AIEOBS.State.ref).kr = 2 ∧
    (witnessPrompt AIEOBS.State.agg).kr = 3 ∧
    (witnessPrompt AIEOBS.State.ref).knr = 2 ∧
    (witnessPrompt AIEOBS.State.agg).knr = 1 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · norm_num [witnessModel, witnessPrompt, PromptState.rateRatio]
  · norm_num [witnessModel, witnessPrompt, PromptState.rateRatio]

theorem witness_rateRatio_values :
    (witnessPrompt AIEOBS.State.ref).rateRatio = (1 : ℝ) / 2 ∧
    (witnessPrompt AIEOBS.State.agg).rateRatio = (3 : ℝ) / 4 := by
  constructor <;> norm_num [witnessPrompt, PromptState.rateRatio]

theorem witness_equal_totalRate :
    (witnessPrompt AIEOBS.State.ref).kr + (witnessPrompt AIEOBS.State.ref).knr =
      (witnessPrompt AIEOBS.State.agg).kr + (witnessPrompt AIEOBS.State.agg).knr := by
  norm_num [witnessPrompt]

/-- The main theorem instantiated on the concrete witness: the left observed
and intrinsic enhancements hold, the calibrated criterion agrees with the
rate-ratio and `kr τ` comparisons, and the `knr > 0` premise consequence holds. -/
theorem witness_composition :
    AIEOBS.ObservedEnhancement witnessModel ∧
    (∀ s, witnessModel.Phi s = (witnessRealization.state s).rateRatio) ∧
    (AIEOBS.signalRatio witnessModel =
      (witnessPrompt AIEOBS.State.agg).yield /
        (witnessPrompt AIEOBS.State.ref).yield) ∧
    (AIEOBS.ObservedEnhancement witnessModel ↔
      (witnessPrompt AIEOBS.State.ref).rateRatio <
        (witnessPrompt AIEOBS.State.agg).rateRatio) ∧
    (AIEOBS.ObservedEnhancement witnessModel ↔
      (witnessPrompt AIEOBS.State.ref).rateMulLifetime <
        (witnessPrompt AIEOBS.State.agg).rateMulLifetime) ∧
    (∀ s, 0 < (witnessRealization.state s).knr) := by
  have h := Result witnessRealization witness_calibrated
  exact ⟨witness_observed, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1⟩

/-- Numeric composition: the calibrated criterion is the true comparison
`1/2 < 3/4`, and the `kr τ` comparison is `2 · (1/4) = 1/2 < 3/4 = 3 · (1/4)`. -/
theorem witness_comparison_numeric :
    (AIEOBS.ObservedEnhancement witnessModel ↔ (1 : ℝ) / 2 < (3 : ℝ) / 4) ∧
    ((witnessPrompt AIEOBS.State.ref).rateMulLifetime = (1 : ℝ) / 2) ∧
    ((witnessPrompt AIEOBS.State.agg).rateMulLifetime = (3 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := calibrated_iff_rateRatio witnessRealization witness_calibrated
    change AIEOBS.ObservedEnhancement witnessModel ↔
      (witnessPrompt AIEOBS.State.ref).rateRatio <
        (witnessPrompt AIEOBS.State.agg).rateRatio at h
    rw [witness_rateRatio_values.1, witness_rateRatio_values.2] at h
    exact h
  · norm_num [witnessPrompt, PromptState.rateMulLifetime, PromptState.lifetime,
      PHOTONQY.lifetime, PHOTONQY.totalRate]
  · norm_num [witnessPrompt, PromptState.rateMulLifetime, PromptState.lifetime,
      PHOTONQY.lifetime, PHOTONQY.totalRate]

/-- Matched-total-decay-rate corollary instantiated on the witness: the
calibrated criterion is equivalent to `kr_ref < kr_agg` (`2 < 3`) and to
`knr_agg < knr_ref` (`1 < 2`). -/
theorem witness_equalTotal_comparison :
    (AIEOBS.ObservedEnhancement witnessModel ↔ (2 : ℝ) < 3) ∧
    (AIEOBS.ObservedEnhancement witnessModel ↔ (1 : ℝ) < 2) := by
  constructor
  · rw [calibrated_iff_radiativeRate_of_equalTotal witnessRealization
      witness_calibrated witness_equal_totalRate]
    norm_num [witnessRealization, witnessPrompt]
  · rw [calibrated_iff_nonradiativeRate_of_equalTotal witnessRealization
      witness_calibrated witness_equal_totalRate]
    norm_num [witnessRealization, witnessPrompt]

/-- Numeric photon-count witness under B2: `N_γ,ref = 1`, `N_γ,agg = 3/4`, so
the left observed signals are `I_ref = 1 = g_ref N_γ,ref` and
`I_agg = 3/2 = g_agg N_γ,agg`. -/
theorem witness_signal_as_photonCount :
    PHOTONQY.photonCount 2 2 2 = 1 ∧
    PHOTONQY.photonCount 1 3 1 = (3 : ℝ) / 4 ∧
    AIEOBS.observedSignal witnessModel AIEOBS.State.ref =
      witnessModel.g AIEOBS.State.ref * PHOTONQY.photonCount 2 2 2 ∧
    AIEOBS.observedSignal witnessModel AIEOBS.State.agg =
      witnessModel.g AIEOBS.State.agg * PHOTONQY.photonCount 1 3 1 := by
  have hphot : PHOTONQY.photonCount 2 2 2 = 1 ∧
      PHOTONQY.photonCount 1 3 1 = (3 : ℝ) / 4 := by
    constructor
    · rw [PHOTONQY.photonCount_eq (by norm_num) (by norm_num)]
      norm_num
    · rw [PHOTONQY.photonCount_eq (by norm_num) (by norm_num)]
      norm_num
  refine ⟨hphot.1, hphot.2, ?_, ?_⟩
  · simpa [witnessRealization, witnessPrompt] using
      observedSignal_eq_gain_mul_photonCount witnessRealization
        witnessCountBridge AIEOBS.State.ref
  · simpa [witnessRealization, witnessPrompt] using
      observedSignal_eq_gain_mul_photonCount witnessRealization
        witnessCountBridge AIEOBS.State.agg

/-- Numeric boundary witness: the right model at `knr = 0` has yield one and
fails the left upper bound. -/
theorem witness_knr_zero_boundary :
    PHOTONQY.quantumYield 1 2 0 = 1 ∧
      ¬ (PHOTONQY.quantumYield 1 2 0 < 1) :=
  boundary_knr_zero_excluded (by norm_num) (by norm_num)

end ChemRelation
