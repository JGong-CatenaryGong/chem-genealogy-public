import Statements

/-!
# TH-000213 — TH-000215 relation entry point

Primary declaration: `ChemRelation.Result` (`distinguishability`).

The relation is proved inside the product candidate space described in
`report.json`: a left datum is a triple of KATO `CoulombRadialChannel`s with
their channel identifications, and a right datum is a CASSCF/full-CI tuple
`(FullCIModel, ActiveUnitary, CIOperator, state)`.  No physical bridge identifies
a radial profile with a configuration-space vector, or a cusp derivative with a
CASSCF energy.

`ChemRelation.Result` combines the accepted primary theorems
`ChemLean.KATO.kato_cusp_conditions` and
`ChemLean.CASSCF.casscf_activeUnitary_invariance` with explicit witnesses that
the two real readouts vary independently: fixing the right datum permits cusp
slopes `-2` and `-4`; fixing the left datum permits Rayleigh energies `1` and
`0`.  Therefore the two theories are mutually distinguishable in the precise
sense of non-determination, and no stronger equivalence, implication or
composition is claimed.

Auxiliary declarations: `ChemRelation.boundary_exclusion_point` records the
same-parameter/different-readout boundary witness, and
`ChemRelation.witness_concrete` bundles inhabitedness and concrete values.
-/

#print axioms ChemRelation.Result
#print axioms ChemRelation.boundary_exclusion_point
#print axioms ChemRelation.witness_concrete