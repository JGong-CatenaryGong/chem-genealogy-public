import Theory

/-! 公理审计：对全部主定理、辅助定理与非平凡性见证执行 `#print axioms`。
Axiom audit: runs `#print axioms` on every main theorem, auxiliary theorem, and nontriviality
witness. 期望只出现 `propext`、`Classical.choice`、`Quot.sound`。
Only `propext`, `Classical.choice`, and `Quot.sound` are expected. -/

#print axioms Carothers.groupsLeft_deficient
#print axioms Carothers.groupsLeft_excess
#print axioms Carothers.conversionOfExtent_extent
#print axioms Carothers.carothers_denom_pos
#print axioms Carothers.stoichRatio_eq
#print axioms Carothers.hasSum_succ_mul_geometric
#print axioms Carothers.hasSum_succ_sq_mul_geometric
#print axioms Carothers.floryNumberFraction_sum
#print axioms Carothers.floryWeightFraction_sum
#print axioms Carothers.xn_from_counts
#print axioms Carothers.carothers_balanced
#print axioms Carothers.floryNumberAverage_eq
#print axioms Carothers.floryWeightAverage_eq
#print axioms Carothers.dispersity_eq
#print axioms Carothers.tendsto_xn_atTop
#print axioms Carothers.tendsto_xn_finite
#print axioms Carothers.tendsto_dispersity
#print axioms Carothers.witness_balanced
#print axioms Carothers.witness_counts
#print axioms Carothers.witness_imbalance
#print axioms Carothers.witness_moments
#print axioms Carothers.witness_dispersity
#print axioms Carothers.carothers_equation
#print axioms Carothers.carothers_limits
