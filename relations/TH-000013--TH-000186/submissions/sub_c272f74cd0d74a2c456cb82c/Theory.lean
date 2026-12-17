import Statements

/-!
# TH-000013 <-> TH-000186 — relation entry point

Primary declaration: `ChemRelation.Result` (`mathematicalCoincidence`).

The candidate relation is an algebraic normalization/gauge coincidence
between the WHAM gauge theorem (TH-000013) and the Metropolis canonical
sampling theorem (TH-000186): both sides pull the common Boltzmann scalar
`exp (-(β * C))` out of a finite sum, with opposite normalization behavior.
On the left (`WHAM.rescaledPmf`), unit grid mass holds iff `C = 0`
(`WHAM.gauge_rescaled_normalized_iff`); on the right, shifting the energy by
`C` scales the weights and partition function by the same scalar while `pi`,
`accept` and the transition kernel `P` are invariant
(`ChemRelation.shiftEnergy_*`).

Boundary facts: `ChemRelation.boundary_exclusion_point` (at `C = 1` the
rescaled left witness loses unit mass while the right `boolChain` keeps
`pi`, and the energy function really changes) and
`ChemRelation.witness_concrete` (a concrete non-empty instance at `β = 1`,
`C = 1`).
-/

#print axioms ChemRelation.Result
#print axioms ChemRelation.boundary_exclusion_point
#print axioms ChemRelation.witness_concrete