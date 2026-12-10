import Proofs

/-!
# Axiom audit for the parent–daughter equilibrium theory (card `TH-000138`)

Every declaration below is proved in `Proofs/`; the `#print axioms` commands are the
audit trail and must report only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms EQChain.equilibrium_main
#print axioms EQChain.numberRatio_tendsto_limit
#print axioms EQChain.activityRatio_tendsto_limit
#print axioms EQChain.finite_time_below_limit
#print axioms EQChain.seededNumberRatio_tendsto_limit
#print axioms EQChain.secular_activityRatio_tendsto_one
#print axioms EQChain.secular_activity_tendsto
#print axioms EQChain.secular_number_tendsto_one
#print axioms EQChain.numberRatio_tendsto_atTop_of_lt
#print axioms EQChain.rate_balance_tendsto_zero
#print axioms EQChain.nontriviality
