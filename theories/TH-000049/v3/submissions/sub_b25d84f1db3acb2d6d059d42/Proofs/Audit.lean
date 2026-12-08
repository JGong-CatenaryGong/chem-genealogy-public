/-
  Axiom audit for TH-000049.  Every declaration below is checked with
  `#print axioms`; the expected output contains only propext, Classical.choice
  and Quot.sound (or no axioms at all).
-/
import Statements

#print axioms VAR.variational_upper_bound
#print axioms VAR.variational_eq_iff_ground_eigenspace
#print axioms VAR.ground_eigenstate_attains
#print axioms VAR.variational_eq_iff_ground_eigenstate_of_nondegenerate
#print axioms VAR.ExpansionModel.gap_tsum_eq
#print axioms VAR.ExpansionModel.gap_summable
#print axioms VAR.ExpansionModel.gap_term_nonneg
#print axioms VAR.ExpansionModel.gap_nonneg
#print axioms VAR.ExpansionModel.weight_nonneg
#print axioms VAR.witness_groundState_attains
#print axioms VAR.witness_groundState_isGroundEigenstate
#print axioms VAR.witness_mixedState_strict
#print axioms VAR.witness_mixedState_upper_bound
#print axioms VAR.witness_normalization_load_bearing
#print axioms VAR.witness_eq_iff_ground_eigenstate
