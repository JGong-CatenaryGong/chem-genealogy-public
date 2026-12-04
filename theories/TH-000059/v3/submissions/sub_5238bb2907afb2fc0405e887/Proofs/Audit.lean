/-
  Axiom audit for TH-000059.  Every declaration below is checked with
  `#print axioms`; the expected output contains only propext, Classical.choice
  and Quot.sound (or no axioms at all).
-/
import Statements

#print axioms CSDM.closed_shell_trace_identity
#print axioms CSDM.density_matrix_hermitian_statement
#print axioms CSDM.densityMatrix_hermitian
#print axioms CSDM.sum_densityMatrix_mul
#print axioms CSDM.forward_sum_eq_two_mul_occ
#print axioms CSDM.integral_density_eq_forward
#print axioms CSDM.trace_sum_eq_two_mul_occ
#print axioms CSDM.witness_overlap_pairing
#print axioms CSDM.witness_normalized
#print axioms CSDM.witness_densityMatrix_nonzero
#print axioms CSDM.witness_trace_numeric
#print axioms CSDM.witness_closed_shell_trace_identity
#print axioms CSDM.witness_bad_not_normalized
#print axioms CSDM.witness_bad_trace_numeric
