import Statements
import Proofs.Witness

/-!
# Lindemann mechanism: axiom audit

Prints the axiom dependencies of the main bundled results, the individual
falloff and pressure-limit theorems, and the concrete witness checks.
-/

#print axioms LINDEMANN.bimolecular_rate_dimension_consistent
#print axioms LINDEMANN.unimolecular_rate_dimension_consistent
#print axioms LINDEMANN.steadyState_netRate_zero
#print axioms LINDEMANN.steadyState_unique
#print axioms LINDEMANN.productRate_eq_effectiveRateCoefficient
#print axioms LINDEMANN.lindemann_steadyState_rate_law
#print axioms LINDEMANN.hasDerivAt_effectiveRateCoefficient
#print axioms LINDEMANN.derivative_effectiveRateCoefficient_pos
#print axioms LINDEMANN.effectiveRateCoefficient_inv
#print axioms LINDEMANN.effectiveRateCoefficient_strictMonoOn
#print axioms LINDEMANN.effectiveRateCoefficient_lowPressure
#print axioms LINDEMANN.effectiveRateCoefficient_highPressure
#print axioms LINDEMANN.lindemann_pressure_falloff
#print axioms LINDEMANN.productRate_lowPressure_limit
#print axioms LINDEMANN.productRate_lowPressure_equiv
#print axioms LINDEMANN.productRate_highPressure_limit
#print axioms LINDEMANN.benchmark_nontrivial
#print axioms LINDEMANN.exists_nontrivial_mechanism
