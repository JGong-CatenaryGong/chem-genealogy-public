/-
  Proofs for the formal compatibility / independence analysis between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000236  Non-CI Vibronic Relaxation and Franck-Condon-Weighted Nonradiative Rates

  Every lemma below is derived from the two accepted interface copies.  The
  only cross-theory definition is the explicit candidate energy-gap bridge B1;
  no chemical identification of force constants, populations, overlaps,
  densities or rates is assumed.
-/
import Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemRelation

noncomputable section

set_option linter.unusedVariables false

/-! ## Left-side VPT2 computations -/

/-- In the one-mode test model with zero quartic constant the VPT2 energy is
    purely harmonic, `G(v) = v + 1/2`. -/
theorem chi_oneModeModel_zero (r s : Fin 1) :
    VPT2.chi (VPT2.oneModeModel 0) r s = 0 := by
  have h : r = s := Subsingleton.elim r s
  subst h
  simp [VPT2.chi, VPT2.chiDiag, VPT2.oneModeModel]

theorem vpt2Energy_oneModeModel_zero (v : Fin 1 → ℕ) :
    VPT2.vpt2Energy (VPT2.oneModeModel 0) v = (v 0 : ℝ) + 1 / 2 := by
  unfold VPT2.vpt2Energy
  have hsum : (∑ p ∈ VPT2.orderedPairs 1,
      VPT2.chi (VPT2.oneModeModel 0) p.1 p.2 *
        ((v p.1 : ℝ) + 1 / 2) * ((v p.2 : ℝ) + 1 / 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [chi_oneModeModel_zero p.1 p.2]
    ring
  rw [hsum]
  simp [VPT2.oneModeModel]

/-- The left transition energy from `v = 0` to `v = 1` in the harmonic
    one-mode model is `1` (in cm⁻¹). -/
theorem leftTransitionEnergy_oneModeModel_zero :
    leftTransitionEnergy (VPT2.oneModeModel 0)
      (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) = 1 := by
  unfold leftTransitionEnergy
  rw [vpt2Energy_oneModeModel_zero, vpt2Energy_oneModeModel_zero]
  norm_num

/-- The one-mode model with `ω = 0` is not `Regular`. -/
theorem nonregularOneMode_not_regular : ¬ VPT2.Regular nonregularOneMode := by
  intro h
  have hω : nonregularOneMode.omega 0 ≠ 0 := h.1 0
  simp [nonregularOneMode] at hω

/-- The left zero-point energy of the `a = 64` one-mode model is `3/2`. -/
theorem zpe64_value :
    VPT2.zeroPointEnergy (VPT2.oneModeModel 64) = 3 / 2 := by
  rw [VPT2.oneModeModel_zeroPointEnergy 64]
  norm_num

/-- The left zero-point energy of the `a = -64` one-mode model is `-1/2`. -/
theorem zpeNeg64_value :
    VPT2.zeroPointEnergy (VPT2.oneModeModel (-64)) = -1 / 2 := by
  rw [VPT2.oneModeModel_zeroPointEnergy (-64)]
  norm_num

/-- The left zero-point energy is not determined by the right-side data: two
    different VPT2 models give two different values. -/
theorem zpe_values_differ :
    VPT2.zeroPointEnergy (VPT2.oneModeModel 64) ≠
      VPT2.zeroPointEnergy (VPT2.oneModeModel (-64)) := by
  rw [zpe64_value, zpeNeg64_value]
  norm_num

/-- A concrete exclusion of a direct identification of the left anharmonic
    zero-point correction with the right Franck-Condon-weighted density: at
    `a = -64` the left value is `-1`, while the right witness value is `1/16`. -/
theorem anharmonicZPE_ne_fcWeightedDensity :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) ≠
      NCVR.fcWeightedDensity NCVR.witnessAggDensity := by
  rw [VPT2.oneModeModel_anharmonic_negative, NCVR.witness_agg_W_value]
  norm_num

/-! ## Right-side NCVR computations -/

/-- The aggregated-environment witness has strictly positive nonradiative rate
    `1/16`. -/
theorem witnessAggEnv_rate_pos : 0 < NCVR.environmentRate NCVR.witnessAggEnv := by
  simpa [NCVR.environmentRate, NCVR.witnessAggEnv] using
    NCVR.witness_rate_positivity

/-- The zero-density environment has rate `0`. -/
theorem witnessZeroEnv_rate_zero : NCVR.environmentRate witnessZeroEnv = 0 := by
  unfold witnessZeroEnv NCVR.environmentRate NCVR.nonradiativeRate NCVR.absSq
  rw [NCVR.witness_zero_W_value]
  ring

/-- The two concrete environments have different rates (`1/16` versus `1/8`),
    hence the right rate is not fixed by the left VPT2 data alone. -/
theorem witness_rate_distinction :
    NCVR.environmentRate NCVR.witnessAggEnv ≠
      NCVR.environmentRate NCVR.witnessSolEnv := by
  rw [NCVR.witness_env_rate_values.1, NCVR.witness_env_rate_values.2]
  norm_num

/-! ## Candidate bridge B1 -/

/-- The explicit energy-gap bridge B1 is satisfiable: with the harmonic
    one-mode model (`a = 0`), the transition `0 → 1` has energy `1`, matching
    the right aggregated-environment witness gap `ΔE = 1`. -/
theorem witness_bridge : ∃ B : GapBridge 1 (Fin 1) (Fin 1), bridgePremise B := by
  refine ⟨{
    M := VPT2.oneModeModel 0
    E := NCVR.witnessAggEnv
    vInit := fun _ : Fin 1 => 0
    vFinal := fun _ : Fin 1 => 1
    gap_eq := ?_ }, ?_⟩
  · unfold rightEnergyGap leftTransitionEnergy
    simp [NCVR.witnessAggEnv, NCVR.witnessAggDensity,
      vpt2Energy_oneModeModel_zero]
  · refine ⟨VPT2.oneModeModel_regular 0, ?_, ?_, ?_⟩
    · simp [NCVR.witnessAggEnv]
    · simp [NCVR.witnessAggEnv]
    · exact NCVR.witness_agg_W_pos

/-- Joint satisfiability of both sides under the explicit bridge. -/
theorem witness_bridge_joint :
    ∃ B : GapBridge 1 (Fin 1) (Fin 1), bridgePremise B := witness_bridge

/-! ## Independence of the two applicability conditions -/

/-- The right-side positivity result does not require left-side regularity:
    a non-regular one-mode VPT2 model can accompany the positive-rate right
    witness environment. -/
theorem nonregular_with_positive_rate :
    ∃ (M : VPT2.VPT2Model 1) (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)),
      ¬ VPT2.Regular M ∧ 0 < NCVR.environmentRate E :=
  ⟨nonregularOneMode, NCVR.witnessAggEnv,
    nonregularOneMode_not_regular, witnessAggEnv_rate_pos⟩

/-- Left-side regularity does not force right-side strict positivity: a
    regular one-mode VPT2 model can accompany the zero-density environment,
    whose rate is `0`. -/
theorem regular_with_zero_rate :
    ∃ (M : VPT2.VPT2Model 1) (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)),
      VPT2.Regular M ∧ NCVR.environmentRate E = 0 :=
  ⟨VPT2.oneModeModel 0, witnessZeroEnv,
    VPT2.oneModeModel_regular 0, witnessZeroEnv_rate_zero⟩

/-- For every left VPT2 model the right rate can take at least two different
    values, so it is not a function of the left model alone. -/
theorem rate_not_determined_by_VPT2 (M : VPT2.VPT2Model 1) :
    ∃ E₁ E₂ : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1),
      NCVR.environmentRate E₁ ≠ NCVR.environmentRate E₂ :=
  ⟨NCVR.witnessAggEnv, NCVR.witnessSolEnv, witness_rate_distinction⟩

/-- For every right environment the left zero-point energy can take at least
    two different values, so it is not a function of the right environment
    alone. -/
theorem zpe_not_determined_by_NCVR
    (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)) :
    ∃ M₁ M₂ : VPT2.VPT2Model 1,
      VPT2.zeroPointEnergy M₁ ≠ VPT2.zeroPointEnergy M₂ :=
  ⟨VPT2.oneModeModel 64, VPT2.oneModeModel (-64), zpe_values_differ⟩

end

end ChemRelation
