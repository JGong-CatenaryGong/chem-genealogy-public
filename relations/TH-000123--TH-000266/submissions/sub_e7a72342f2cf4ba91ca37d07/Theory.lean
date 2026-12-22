import Proofs

/-!
# ChemRelation — relation between TH-000123 and TH-000266

**Relation kind: `conditionalComposition`.**

On the shared finite-discrete Boltzmann ensemble the two accepted artifacts
compose:

* **Left (TH-000123, Boltzmann–Gibbs statistical entropy):** for a finite
  nonempty state space `ι` and normalized probability vector `p`,
  `Boltz.gibbsEntropy kB p = kB * ∑ i, -p i log (p i)` with the `0 log 0 = 0`
  convention (`Boltz.entropyTerm`); the uniform distribution is the unique
  maximizer of `Boltz.shannonEntropy` and achieves `Boltz.boltzmannEntropy`.
* **Right (TH-000266, isothermal–isobaric enthalpy response and
  fluctuations):** the general Boltzmann-weighted ensemble on a measure space
  (`NPT.nptWeight`, `NPT.nptZ`, `NPT.nptM1`, `NPT.nptM2`, `NPT.nptMeanH`,
  `NPT.nptVarH`, `NPT.nptLogZ`) with the response theorem
  `NPT.general_ensemble_response` giving `⟨H⟩ = -∂β ln Z`,
  `Var(H) = ∂²β ln Z ≥ 0`.

Instantiating the right-hand measure space on a finite type with the counting
measure `discreteMeasure = Measure.count` yields the normalized Boltzmann
weight `q = discreteBoltzProb E V β p`.  The main declaration
`ChemRelation.Result` proves:

1. `q` is a left-hand probability vector (`0 ≤ q`, `∑ q = 1`);
2. the **entropy–free-energy identity**
   `Boltz.gibbsEntropy kB q = kB * (NPT.nptLogZ μ E V p β + β * NPT.nptMeanH μ E V β p)`;
3. the **canonical maximum-entropy principle**: among all normalized `r` with
   the same mean enthalpy, `Boltz.gibbsEntropy kB r ≤ Boltz.gibbsEntropy kB q`,
   with equality iff `r = q`;
4. the right-hand **response identities** `⟨H⟩ = -∂β ln Δ_N`,
   `Var(H) = ∂²β ln ΔN ≥ 0` instantiated on the finite discrete ensemble.

`ChemRelation.boundary` records the consistency boundary: constant enthalpy
recovers the left uniform maximizer `Boltz.uniformDist ι` and
`Boltz.boltzmannEntropy kB Ω`; non-constant enthalpy gives strict
submaximality.  `ChemRelation.witness_instance` inhabits the bridge with the
concrete two-state model `(witnessE, witnessV, β = 1, p = 0, kB = 1)`:
`q = ![2/3, 1/3]`, `S_G = log(3/2) + (1/3) log 2 < log 2`, and positive
enthalpy variance.
-/

namespace ChemRelation

#print axioms Result
#print axioms boundary
#print axioms witness_instance
#print axioms discrete_gibbsEntropy_variational
#print axioms gibbsEntropy_discreteBoltzProb
#print axioms discrete_general_ensemble_response

/-- Bundled relation record. -/
structure RelationBundle where
  result : ResultStatement
  boundary : BoundaryStatement
  witness : WitnessStatement

theorem relation_bundle : RelationBundle :=
  ⟨Result, boundary, witness_instance⟩

end ChemRelation
