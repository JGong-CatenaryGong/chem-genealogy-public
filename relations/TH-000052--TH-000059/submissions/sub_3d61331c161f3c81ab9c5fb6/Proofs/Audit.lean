/-
  Axiom audit for the relation artifact.  Every declaration below is checked
  with `#print axioms`; the expected output contains only `propext`,
  `Classical.choice` and `Quot.sound` (or no axioms at all).  No `sorry`,
  `admit`, custom axiom, `native_decide` or `unsafe` is used anywhere in the
  package.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.trace_eq_electron_count
#print axioms ChemRelation.integral_lcao_overlap
#print axioms ChemRelation.orthonormal_iff_integral_delta
#print axioms ChemRelation.orthonormal_implies_normalized
#print axioms ChemRelation.densityFunction_eq_closedShell_sum
#print axioms ChemRelation.integral_density_eq_two_mul_occ
#print axioms ChemRelation.normalized_not_orthonormal
#print axioms ChemRelation.trace_with_weaker_premise
#print axioms ChemRelation.pauli_blindness
#print axioms ChemRelation.witness_orthonormal
#print axioms ChemRelation.witness_composition
#print axioms ChemRelation.witness_trace_numeric
#print axioms ChemRelation.witness_density_numeric
#print axioms ChemRelation.witness_sd_wave_nonzero
#print axioms ChemRelation.witness_coincident_vanishes
#print axioms ChemRelation.witness_spin_pair_distinct
