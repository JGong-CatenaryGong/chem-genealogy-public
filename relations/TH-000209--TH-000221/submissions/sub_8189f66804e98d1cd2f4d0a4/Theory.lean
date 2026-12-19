import Statements

/-!
# Conditional composition of TH-000209 and TH-000221

`ChemRelation.Result` instantiates the right exact-factorization theory
(TH-000221, `EXF`) on the complexified finite-mode fermionic Fock space of the
left theory (TH-000209, `FOCK`) through the symbol map `ChemRelation.ofFock`,
under the explicit bridge premise `ChemRelation.bridgePremise`.

The composition delivers, on left Fock states, the right product
reconstruction, partial normalization, marginal identity and gauge uniqueness,
and identifies the left coordinate `ℓ²` normalization with the right marginal
density (`ChemRelation.marginalDensity_ofFock`,
`ChemRelation.marginalDensity_vacuum`).  Two left structures are read in the
right language: the fermionic exchange sign is the right half-period phase
`EXF.phaseFactor hb (π ħ) = -1` (`ChemRelation.exchange_sign_phase`), and
Pauli exclusion produces nodal configurations that have no normalized
factorization (`ChemRelation.cre_occupied_no_normalized_factorization`).

`ChemRelation.familyResult` applies the right family theorem to the whole left
occupation basis.  `ChemRelation.witnessResult` and
`ChemRelation.witness_nonempty` give a concrete nonempty two-mode instance.
`ChemRelation.exclusion_sign_not_gauge` and
`ChemRelation.exclusion_gauge_group_strictly_larger` record why the composition
is not promoted to model or result equivalence.
-/
