/-
  ChemRelation — root entry module for the relation probe between

  * TH-000053 v3 "Hartree–Fock Self-Consistent-Field Theory"
    (Hartree–Fock自洽场理论, `HFSCF`), and
  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (对称性匹配基的分块对角化, `SYMBLK`).

  Relation kind: `conditionalComposition` (symmetry-adapted SCF).

  The main declaration is `ChemRelation.Result` (in `Statements.lean`):
  when the spin-orbital space of the Hartree–Fock model is a direct sum of
  symmetry blocks carrying irreducible, pairwise inequivalent representations of
  a finite point group, and when the one-electron part is point-group invariant,
  the Coulomb-minus-exchange contribution is equivariant, and the occupied set is
  symmetry-complete (all explicit hypotheses), then the Fock operator of the left
  endpoint is point-group invariant and the right endpoint's theory applies to it:
  vanishing cross-block matrix elements, a block-diagonal Fock matrix in the
  symmetry-adapted basis, decoupling of the Roothaan–Hall problem into symmetry
  blocks with definite symmetry labels and a basis-change invariant spectrum.
  The composition products are the block decomposition of the occupied Fock
  eigen-orbitals, the matrix (Roothaan–Hall) form of the Fock equations, and the
  existence of symmetry-adapted SCF steps.

  The theorem `ChemRelation.witness` instantiates the result on a concrete
  two-block model with orbital energies `2` and `3`, and
  `ChemRelation.compatibility_boundary` exhibits a model for which only the
  symmetry-completeness premise fails and the decoupling conclusion is false.

  The artifact does not claim definitional identity, model equivalence, result
  equivalence, or a derivation of one theory from the other.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
