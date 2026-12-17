/-
  Relation artifact — proved bridge lemmas.

  The central bridge identifies the left corrected quantum yield with the
  right photon-counting yield of a single prompt emitting state.  Under that
  identification:

  * `PromptState.yield_eq_rateRatio` and `PromptState.yield_eq_rate_mul_lifetime`
    transfer the right main theorem's two yield formulas;
  * `PromptState.yield_lt_one_iff_knr_pos` shows that the left upper bound
    `Φ < 1` is equivalent to a strictly positive nonradiative rate, so the
    right theory's `knr ≥ 0` boundary `knr = 0` (where `Φ = 1`) is excluded
    from the left model class;
  * `calibrated_iff_rateRatio` and `calibrated_iff_rate_mul_lifetime` compose
    the left calibrated criterion with the right yield formulas;
  * under an additional matched-total-decay-rate hypothesis the criterion
    reduces to a comparison of radiative rates (`calibrated_iff_radiativeRate_of_equalTotal`)
    and, equivalently, to the opposite comparison of nonradiative rates
    (`calibrated_iff_nonradiativeRate_of_equalTotal`);
  * `uncalibrated_inflation_invisible_to_right` records that the left theory's
    uncalibrated enhancement construction changes only `B` and `g`, so the
    right kinetic yields (and rates) are unchanged; the right theory therefore
    cannot certify calibration or observed-versus-intrinsic enhancement.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ChemRelation

/-! ## The two right-theory yield formulas, read as statements about a state -/

/-- The right theory's main yield identity in rate-ratio form:
`Φ = kr / (kr + knr)`. -/
theorem PromptState.yield_eq_rateRatio (p : PromptState) :
    p.yield = p.rateRatio := by
  unfold PromptState.yield PromptState.rateRatio
  exact PHOTONQY.quantumYield_eq_rateRatio p.N0_pos p.kr_pos p.knr_nonneg

/-- The right theory's main yield identity in radiative-rate-times-lifetime
form: `Φ = kr · τ`. -/
theorem PromptState.yield_eq_rate_mul_lifetime (p : PromptState) :
    p.yield = p.rateMulLifetime := by
  unfold PromptState.yield PromptState.rateMulLifetime PromptState.lifetime
  exact PHOTONQY.quantumYield_eq_rate_mul_lifetime p.N0_pos p.kr_pos p.knr_nonneg

/-- The lower bound `0 < Φ` follows from the right theory's own assumptions
`N0 > 0`, `kr > 0`, `knr ≥ 0` and the photon-count integral. -/
theorem PromptState.yield_pos (p : PromptState) : 0 < p.yield := by
  unfold PromptState.yield PHOTONQY.quantumYield
  exact div_pos (PHOTONQY.photonCount_pos p.N0_pos p.kr_pos p.knr_nonneg) p.N0_pos

/-- **Assumption-compatibility equivalence.**  Inside the right theory's model
class, the left upper bound `Φ < 1` holds exactly when the nonradiative rate is
strictly positive.  In particular `knr = 0` gives `Φ = 1`, which the left card
excludes. -/
theorem PromptState.yield_lt_one_iff_knr_pos (p : PromptState) :
    p.yield < 1 ↔ 0 < p.knr := by
  unfold PromptState.yield
  rw [PHOTONQY.quantumYield_eq_rateRatio p.N0_pos p.kr_pos p.knr_nonneg]
  have hk : 0 < p.kr + p.knr := by linarith [p.kr_pos, p.knr_nonneg]
  rw [div_lt_one hk]
  constructor <;> intro h <;> linarith

/-- The boundary case `knr = 0` of the right theory: the yield is exactly one. -/
theorem yield_one_of_knr_zero {N0 kr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) :
    PHOTONQY.quantumYield N0 kr 0 = 1 := by
  rw [PHOTONQY.quantumYield_eq_rateRatio hN0 hkr (le_refl 0)]
  simpa using div_self (ne_of_gt hkr)

/-- Consequently the right theory's boundary point `knr = 0` does not satisfy
the left premise `Φ < 1`. -/
theorem yield_one_not_left_admissible {N0 kr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) :
    ¬ PHOTONQY.quantumYield N0 kr 0 < 1 := by
  rw [yield_one_of_knr_zero hN0 hkr]
  norm_num

/-! ## Bridge consequences -/

/-- Left corrected yield equals the right rate ratio. -/
theorem phi_eq_rateRatio {M : AIEOBS.MeasurementModel} (R : RateRealization M)
    (s : AIEOBS.State) : M.Phi s = (R.state s).rateRatio := by
  rw [R.yield_eq s]
  exact (R.state s).yield_eq_rateRatio

/-- Left corrected yield equals `kr · τ` for the realizing prompt state. -/
theorem phi_eq_rate_mul_lifetime {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (s : AIEOBS.State) :
    M.Phi s = (R.state s).rateMulLifetime := by
  rw [R.yield_eq s]
  exact (R.state s).yield_eq_rate_mul_lifetime

/-- **Premise consequence.**  The left strict upper bound `Φ_s < 1`, together
with the bridge, forces a strictly positive nonradiative rate for every
realizing state.  This is the left premise that the right theory's `knr ≥ 0`
does not supply by itself. -/
theorem RateRealization.knr_pos {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (s : AIEOBS.State) : 0 < (R.state s).knr := by
  have hlt : (R.state s).yield < 1 := by
    rw [← R.yield_eq s]
    exact M.Phi_lt_one s
  exact ((R.state s).yield_lt_one_iff_knr_pos).mp hlt

/-- The left lower bound `0 < Φ_s` is automatic once the bridge holds, because
the right theory already proves positivity of its photon-counting yield. -/
theorem RateRealization.phi_pos {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (s : AIEOBS.State) : 0 < M.Phi s := by
  rw [R.yield_eq s]
  exact (R.state s).yield_pos

/-- **Calibrated ratio agreement.**  Under calibration, the left observed
signal ratio equals the ratio of the two right photon-counting yields.  This is
the precise sense in which the left calibrated measurement result and the right
yield result agree on the same ratio; it is conditional on B1 and calibration,
not a global equivalence of the two theories. -/
theorem calibrated_signalRatio_eq_yieldRatio {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hcal : AIEOBS.Calibrated M) :
    AIEOBS.signalRatio M =
      (R.state AIEOBS.State.agg).yield / (R.state AIEOBS.State.ref).yield := by
  rw [AIEOBS.calibrated_ratio_identity M hcal]
  rw [R.yield_eq AIEOBS.State.agg, R.yield_eq AIEOBS.State.ref]

/-! ## Composition of the left calibrated criterion with the right yield -/

/-- **Main comparison.**  Under the left calibration condition
`g_agg B_agg = g_ref B_ref`, raw observed enhancement is equivalent to the
right-theory comparison of the two photon-counting yields in rate-ratio form. -/
theorem calibrated_iff_rateRatio {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hcal : AIEOBS.Calibrated M) :
    AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.ref).rateRatio <
        (R.state AIEOBS.State.agg).rateRatio := by
  rw [AIEOBS.calibrated_iff_intrinsic M hcal]
  unfold AIEOBS.IntrinsicAIE
  rw [phi_eq_rateRatio R AIEOBS.State.ref, phi_eq_rateRatio R AIEOBS.State.agg]

/-- **Main comparison, `kr τ` form.**  Under calibration, observed enhancement
is equivalent to `kr_ref τ_ref < kr_agg τ_agg`. -/
theorem calibrated_iff_rate_mul_lifetime {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hcal : AIEOBS.Calibrated M) :
    AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.ref).rateMulLifetime <
        (R.state AIEOBS.State.agg).rateMulLifetime := by
  rw [AIEOBS.calibrated_iff_intrinsic M hcal]
  unfold AIEOBS.IntrinsicAIE
  rw [phi_eq_rate_mul_lifetime R AIEOBS.State.ref,
    phi_eq_rate_mul_lifetime R AIEOBS.State.agg]

/-- **Matched-total-decay-rate corollary.**  If the two realizing states share
the total decay rate `kr + knr` (equivalently the same lifetime), then the
calibrated yield comparison reduces to a comparison of radiative rates:
`Φ_ref < Φ_agg ↔ kr_ref < kr_agg`. -/
theorem calibrated_iff_radiativeRate_of_equalTotal {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hcal : AIEOBS.Calibrated M)
    (htot :
      (R.state AIEOBS.State.ref).kr + (R.state AIEOBS.State.ref).knr =
        (R.state AIEOBS.State.agg).kr + (R.state AIEOBS.State.agg).knr) :
    AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.ref).kr < (R.state AIEOBS.State.agg).kr := by
  rw [calibrated_iff_rateRatio R hcal]
  unfold PromptState.rateRatio
  rw [← htot]
  have hk : 0 <
      (R.state AIEOBS.State.ref).kr + (R.state AIEOBS.State.ref).knr := by
    linarith [(R.state AIEOBS.State.ref).kr_pos,
      (R.state AIEOBS.State.ref).knr_nonneg]
  exact div_lt_div_iff_of_pos_right hk

/-- **Matched-total-decay-rate corollary, nonradiative form.**  Under the same
matched-total-rate condition, yield enhancement is equivalent to a strictly
smaller nonradiative rate in the aggregated state. -/
theorem calibrated_iff_nonradiativeRate_of_equalTotal {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hcal : AIEOBS.Calibrated M)
    (htot :
      (R.state AIEOBS.State.ref).kr + (R.state AIEOBS.State.ref).knr =
        (R.state AIEOBS.State.agg).kr + (R.state AIEOBS.State.agg).knr) :
    AIEOBS.ObservedEnhancement M ↔
      (R.state AIEOBS.State.agg).knr < (R.state AIEOBS.State.ref).knr := by
  rw [calibrated_iff_radiativeRate_of_equalTotal R hcal htot]
  constructor <;> intro h <;> linarith

/-! ## Count normalization bridge: the left signal as a weighted photon count -/

/-- Under count bridge B2, the left observed signal is the right total
radiative photon count multiplied by the left measurement factor
`g_s`: `I_s = g_s · N_γ`.  This is the model-level content of identifying the
absorbed-photon count `B_s` with the initial excited-state population `N0`. -/
theorem observedSignal_eq_gain_mul_photonCount {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (C : CountBridge M R) (s : AIEOBS.State) :
    AIEOBS.observedSignal M s =
      M.g s *
        PHOTONQY.photonCount (R.state s).N0 (R.state s).kr (R.state s).knr := by
  have hN0 : (R.state s).N0 ≠ 0 := ne_of_gt (R.state s).N0_pos
  unfold AIEOBS.observedSignal
  rw [C.B_eq_N0 s, R.yield_eq s]
  unfold PromptState.yield PHOTONQY.quantumYield
  field_simp [hN0]

/-- The combined gain `g_s B_s` under B2 is `g_s N0_s`. -/
theorem gain_eq_g_mul_N0 {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (C : CountBridge M R) (s : AIEOBS.State) :
    AIEOBS.gain M s = M.g s * (R.state s).N0 := by
  unfold AIEOBS.gain
  rw [C.B_eq_N0 s]

/-- Left calibration under B2 is the count balance
`g_agg N0_agg = g_ref N0_ref`. -/
theorem calibrated_iff_countBalance {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (C : CountBridge M R) :
    AIEOBS.Calibrated M ↔
      M.g AIEOBS.State.agg * (R.state AIEOBS.State.agg).N0 =
        M.g AIEOBS.State.ref * (R.state AIEOBS.State.ref).N0 := by
  unfold AIEOBS.Calibrated
  rw [gain_eq_g_mul_N0 R C AIEOBS.State.agg,
    gain_eq_g_mul_N0 R C AIEOBS.State.ref]

/-- Under B2 the left signal ratio is the measurement-gain-weighted ratio of
total radiative photon counts. -/
theorem signalRatio_eq_gain_photonCount_ratio {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (C : CountBridge M R) :
    AIEOBS.signalRatio M =
      (M.g AIEOBS.State.agg *
          PHOTONQY.photonCount (R.state AIEOBS.State.agg).N0
            (R.state AIEOBS.State.agg).kr (R.state AIEOBS.State.agg).knr) /
        (M.g AIEOBS.State.ref *
          PHOTONQY.photonCount (R.state AIEOBS.State.ref).N0
            (R.state AIEOBS.State.ref).kr (R.state AIEOBS.State.ref).knr) := by
  unfold AIEOBS.signalRatio
  rw [observedSignal_eq_gain_mul_photonCount R C AIEOBS.State.agg,
    observedSignal_eq_gain_mul_photonCount R C AIEOBS.State.ref]

/-! ## What the right theory cannot see: uncalibrated inflation -/

/-- **Distinguishability boundary.**  The left theory's uncalibrated
inflation lemma produces a new measurement model `M'` with the same corrected
yields, the same reference side, no calibration, no intrinsic AIE, but observed
enhancement.  Because the right theory sees only the corrected yield, the same
kinetic realization extends to `M'` with identical rates: raw observed
enhancement can be changed arbitrarily by the measurement arrangement while the
right-theoretic description of the emitting states is untouched.  Hence the
right theory cannot certify the left calibration condition or observed
enhancement, and the composition must retain the left calibration hypothesis. -/
theorem uncalibrated_inflation_invisible_to_right {M : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hno : ¬ AIEOBS.IntrinsicAIE M) :
    ∃ M' : AIEOBS.MeasurementModel, ∃ R' : RateRealization M',
      (∀ s, M'.Phi s = M.Phi s) ∧
      ¬ AIEOBS.Calibrated M' ∧
      ¬ AIEOBS.IntrinsicAIE M' ∧
      AIEOBS.ObservedEnhancement M' ∧
      (∀ s,
        (R'.state s).N0 = (R.state s).N0 ∧
        (R'.state s).kr = (R.state s).kr ∧
        (R'.state s).knr = (R.state s).knr) := by
  obtain ⟨M', hPhi, _hg, _hB, hNotCal, hNoAIE, hObs⟩ :=
    AIEOBS.uncalibrated_inflation M hno
  refine ⟨M', R.transport hPhi, hPhi, hNotCal, hNoAIE, hObs, ?_⟩
  intro s
  exact ⟨rfl, rfl, rfl⟩

end ChemRelation
