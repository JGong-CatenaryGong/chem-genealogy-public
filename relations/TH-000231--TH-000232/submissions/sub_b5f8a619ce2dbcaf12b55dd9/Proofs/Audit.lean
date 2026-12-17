/-
  Axiom audit for the TH-000231 / TH-000232 relation package.

  Every principal declaration is checked with `#print axioms`.  The package
  uses no `sorry`, `admit`, custom `axiom`, `native_decide` or `unsafe`.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.calibrated_signalRatio_eq_yieldRatio
#print axioms ChemRelation.calibrated_iff_rateRatio
#print axioms ChemRelation.calibrated_iff_rate_mul_lifetime
#print axioms ChemRelation.calibrated_iff_radiativeRate_of_equalTotal
#print axioms ChemRelation.calibrated_iff_nonradiativeRate_of_equalTotal
#print axioms ChemRelation.RateRealization.knr_pos
#print axioms ChemRelation.PromptState.yield_lt_one_iff_knr_pos
#print axioms ChemRelation.boundary_knr_zero_excluded
#print axioms ChemRelation.bridge_boundary_equivalence
#print axioms ChemRelation.observedSignal_eq_gain_mul_photonCount
#print axioms ChemRelation.calibrated_iff_countBalance
#print axioms ChemRelation.signalRatio_eq_gain_photonCount_ratio
#print axioms ChemRelation.right_theory_blind_to_uncalibrated_measurement
#print axioms ChemRelation.witness_composition
#print axioms ChemRelation.witness_comparison_numeric
#print axioms ChemRelation.witness_equalTotal_comparison
#print axioms ChemRelation.witness_signal_as_photonCount
#print axioms ChemRelation.witness_knr_zero_boundary
