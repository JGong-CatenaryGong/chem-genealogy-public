import Statements

/-!
# TH-000236 (NCVR) <-> TH-000241 (HTVIB) — relation entry point

Primary declaration: `ChemRelation.Result` (`conditionalComposition`).

The candidate relation is a conditional two-channel composition between the
weak-coupling golden-rule nonradiative-rate theory TH-000236 (`NCVR`) and the
first-order Herzberg–Teller dark-state radiative-activation theory TH-000241
(`HTVIB`).

* Template alignment (`ChemRelation.radiativeRate_eq_template`): in the
  Condon-dark case `μ₀ = 0`, the right radiative rate
  `k_r(Q) = C ‖b‖² Q²` is exactly the left rate template
  `NCVR.nonradiativeRate C ‖b‖ (Q²)`, and its ensemble mean is
  `NCVR.nonradiativeRate C ‖b‖ Γ.variance`
  (`ChemRelation.meanRadiativeRate_eq_template`).  Positivity and variance
  monotonicity of the HT radiative rate follow by instantiating the left
  positivity and strict-order theorems (`radiativeRate_pos_via_template`,
  `meanRadiativeRate_lt_of_variance_lt`).
* Two-channel composition (`ChemRelation.Result`): under the explicit bridge
  premise `ChemRelation.bridgePremise` aligning the left radiative input
  `kr` with the right ensemble-mean radiative rate, and under the explicit
  aggregation-shift hypotheses `Γsol.variance < Γagg.variance` and
  `0 ≤ Wagg < Wsol`, the composed quantum yield
  `ChemRelation.composedYield kr γ V W = NCVR.quantumYield kr (NCVR.nonradiativeRate γ V W)`
  strictly increases from the solvent to the aggregated environment.
* Boundary (`ChemRelation.boundary_exclusion_point`): the shared-`kr`
  comparison theorem of the left artifact does not transfer when the HT
  radiative rate differs across environments (`variance 1 ↔ 4`,
  `mean k_r = 1 ↔ 4`); at `Wagg = 1 < 2 = Wsol` the composed yield reverses
  (`1/2 < 2/3`).  `ChemRelation.composedYield_shared_lt` shows that with a
  shared `kr` the composition reduces exactly to
  `NCVR.quantumYield_increases`.
* Non-empty witnesses: `ChemRelation.witness_concrete` and
  `ChemRelation.witness_Result_instance` (at `HTVIB.witnessModel`,
  `HTVIB.twoPointEnv` with variance `1`, and the scaled two-point environment
  `ChemRelation.fourPointEnv` with variance `4`).

The relation is conditional: neither artifact derives the sign of the
aggregation-induced change of `W` or of `σ²`, and the mean-field yield
composition is a bridge convention, not an identity between the two theories.
-/

#print axioms ChemRelation.Result
#print axioms ChemRelation.boundary_exclusion_point
#print axioms ChemRelation.witness_concrete
#print axioms ChemRelation.witness_Result_instance