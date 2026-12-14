import Statements

/-!
# Relation artifact: symmetry-adapted block diagonalization (TH-000063) ↔
# CASSCF active-space unitary invariance (TH-000215)

## Candidate space

A finite point group `G` acts on the active orbitals by a unitary representation
`ρ_orb : G →* ActiveUnitary m`; the accepted right-hand full-CI model `M : FullCIModel m d`
induces the action `g ↦ M.act (ρ_orb g)` on the full CI space.  A bridge equivalence
`e : CIState d ≃ₗ[ℂ] (Π s, V s)` identifies the CI space with symmetry blocks carrying
pairwise inequivalent irreducible complex representations `ρ s` of the same group, and
intertwines the induced CI action with the blockwise action `pointGroupAction ρ`.  The CI
Hamiltonian `H : CIOperator d` is point-group invariant and self-adjoint.

## Relation

Under these explicit bridge premises, the left accepted theorem
`SYMBLK.selection_rule_no_cross_matrix_elements` applies to the CI Hamiltonian transported
to the symmetry blocks, so `H` has no matrix elements between different symmetry blocks and
each block is preserved.  The right accepted theorem
`ChemLean.CASSCF.casscf_energy_invariance` then shows that each point-group operation,
realized as an active-orbital unitary rotation, leaves the variational CASSCF Rayleigh
energy unchanged.  The relation is therefore a `conditionalComposition` of the two accepted
theorems inside the declared candidate space.

## Bridge premises and limitations

The unitary active-orbital representation (`ρ_orb`), the equivariant CI symmetry-block
decomposition (`e`, `ρ`, `hineq`), and point-group invariance of the CI Hamiltonian are
explicit bridge hypotheses, not theorems of either accepted artifact.  The right-hand
symmetry-sector restriction (its A3) is supplied by the left-hand block structure only under
these bridges; spin-adapted configuration state functions and the second-quantized origin of
`FullCIModel.rep` are not constructed.  The left-hand metrical premise `A4` (L²-invariance of
the inner product) is not used because the relation uses the group-level selection rule, not
the finite-matrix overlap block-diagonality.  No mapping between the left generalized
eigenvalues and the right CASSCF variational energy is claimed.  The left-hand accepted
witness `SYMBLK.Witness`, the right-hand truncated-CI counterexample, and the right-hand
1-RDM readout counterexample remain valid compatibility boundaries.

Main declaration: `ChemRelation.Result`.
Nonempty witness: `ChemRelation.Witness.witnessSetup` and
`ChemRelation.Witness.witness_composition`.
-/
