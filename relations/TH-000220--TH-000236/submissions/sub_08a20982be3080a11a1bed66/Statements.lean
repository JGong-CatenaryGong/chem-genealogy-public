/-
  Public statements and diagnostic witnesses for the relation exploration
  between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000236  Non-CI Vibronic Relaxation and Franck-Condon-Weighted Nonradiative Rates

  The package does not certify a substantive implication, model equivalence,
  result equivalence, regime limit or observational equivalence.  `Result`
  collects the formal compatibility and independence facts that bound the
  candidate space: the explicit energy-gap bridge is satisfiable, the two
  applicability conditions are mutually independent, and neither side's data
  determine the other side's main scalar.
-/
import Proofs

namespace ChemRelation

noncomputable section

set_option linter.unusedVariables false

/-- **Primary diagnostic declaration.**  Packages the five compatibility /
    independence facts of `ResultStatement`:

    1. the explicit energy-gap bridge B1 is satisfiable together with both
       sides' main hypotheses;
    2. the right-side positivity theorem does not require left-side `Regular`;
    3. left-side `Regular` does not force right-side strict positivity;
    4. the right rate is not determined by the left VPT2 model alone;
    5. the left zero-point energy is not determined by the right environment
       alone.

    It is an evidence bundle, not a claim of a substantive chemical relation. -/
theorem Result : ResultStatement := by
  refine ⟨witness_bridge, ?_, ?_, ?_, ?_⟩
  · exact nonregular_with_positive_rate
  · exact regular_with_zero_rate
  · intro M
    exact rate_not_determined_by_VPT2 M
  · intro E
    exact zpe_not_determined_by_NCVR E

/-- Concrete exclusion: at `a = 64` the left zero-point energy is `3/2`,
    whereas the right aggregated-environment witness rate is `1/16`.  The two
    main scalars are therefore not universally equal. -/
theorem zpe_ne_rate :
    VPT2.zeroPointEnergy (VPT2.oneModeModel 64) ≠
      NCVR.environmentRate NCVR.witnessAggEnv := by
  rw [zpe64_value, NCVR.witness_env_rate_values.1]
  norm_num

/-- Concrete exclusion of identifying the left anharmonic zero-point
    correction with the right Franck-Condon-weighted density. -/
theorem anharmonic_ne_density :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) ≠
      NCVR.fcWeightedDensity NCVR.witnessAggDensity :=
  anharmonicZPE_ne_fcWeightedDensity

/-- Concrete joint witness: the harmonic one-mode VPT2 model and the
    aggregated golden-rule environment satisfy both sides' main hypotheses
    under the explicit gap bridge. -/
theorem witness_joint_bridge :
    ∃ B : GapBridge 1 (Fin 1) (Fin 1), bridgePremise B :=
  witness_bridge

/-- Concrete left-side regularity witness. -/
theorem witness_regular :
    VPT2.Regular (VPT2.oneModeModel 0) :=
  VPT2.oneModeModel_regular 0

/-- Concrete right-side positive-rate witness. -/
theorem witness_rate_positive :
    0 < NCVR.environmentRate NCVR.witnessAggEnv :=
  witnessAggEnv_rate_pos

end

end ChemRelation
