import Statements

/-!
# Proof entry point and axiom audit

The relation proof is assembled in `Statements.lean`.  This module re-exports it
and prints the axiom dependencies of the main declaration, of the key bridge
lemmas and of the concrete witnesses, so that the allowed-axiom policy
(`propext`, `Classical.choice`, `Quot.sound` only) can be checked by the kernel.
-/

namespace ChemRelation

#print axioms ChemRelation.Result
#print axioms ChemRelation.componentChemicalPotential_eq
#print axioms ChemRelation.act_normal_form
#print axioms ChemRelation.curvature_eq_RT_div_mul_slope
#print axioms ChemRelation.second_deriv_eq_RT_div_mul_slope
#print axioms ChemRelation.critical_temperature_iff_activity_stationary
#print axioms ChemRelation.curvature_eq_zero_iff_activity_stationary
#print axioms ChemRelation.curvature_pos_iff_slope_pos
#print axioms ChemRelation.act_log_activity_deriv
#print axioms ChemRelation.act_no_stationary_activity
#print axioms ChemRelation.regsol_activity_stationary_exists
#print axioms ChemRelation.distinguishability_activity_stationarity
#print axioms ChemRelation.witness_spinodal_stationary
#print axioms ChemRelation.witness_stable_increasing
#print axioms ChemRelation.witness_act_activity_increasing

end ChemRelation
