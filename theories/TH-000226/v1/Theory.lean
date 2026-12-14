/-
  Entry module for TH-000226: NEVPT2 Dyall-Hamiltonian Nonzero-Denominator
  Condition (v1).

  NEVPT2 的 Dyall Hamilton 量非零分母条件（TH-000226）入口模块。

  Main result:
  * `NEVPT2.nevpt2_nonzero_denominator_condition`:
      for a ground-state CASSCF reference in the Dyall zeroth-order model with
      semicanonical core orbital energies ε_i < 0, if the neutral-system
      electron affinity satisfies EA_N = E₀^(0),N − E₀^(0),N+1 < min_i |ε_i|,
      then every external NEVPT2 perturber has a strictly positive zeroth-order
      excitation energy E_μ^(0) − E₀ > 0 and hence a nonzero second-order
      denominator E₀ − E_μ^(0) ≠ 0.
  * `NEVPT2.excitationEnergy_pos_of_ea_lt_minCore`,
    `NEVPT2.denominator_ne_zero_of_ea_lt_minCore`,
    `NEVPT2.secondOrderEnergy_denominators_nonzero`:
      component and finite-sum forms of the same implication.
  * `NEVPT2.witness_denominator_ne_zero`,
    `NEVPT2.threshold_intruder_zero_denominator`,
    `NEVPT2.nonNecessary_condition_not_necessary`:
      concrete non-vacuity, threshold-sharpness, and non-necessity witnesses.

  The statement is a sufficient condition, not a necessary one; the artifact
  does not assert convergence, positivity of contracted Koopmans matrices, or
  behavior for excited references / internally contracted approximations.
-/
import Statements
import Proofs
