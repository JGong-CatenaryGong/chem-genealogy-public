/-
  ChemRelation — root entry module for the relation probe between

  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (对称性匹配基的分块对角化, `SYMBLK`), left endpoint, and
  * TH-000081 v3 "Alternant-Hydrocarbon Orbital Pairing Theorem"
    (交替烃轨道配对定理, `ALTPT`), right endpoint.

  Relation kind: `conditionalComposition` (alternant pairing as a symmetry-adapted
  block statement).

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated verbatim copy of the left artifact
    (`SYMBLK`);
  * `Proofs.RightInterface` — source-annotated verbatim copy of the right artifact
    (`ALTPT`);
  * `Definitions` — the candidate space and symbol mapping (`oddPart`, `evenPart`,
    `RightPairingStatement`), the bridge premises (`BasisChangeInvarianceOn`,
    `BridgePremises`) and the alternating `ℤ₂` action of the bipartition;
  * `Proofs` — technical lemmas;
  * `Statements` — the main declaration `ChemRelation.Result`, the witness, the
    boundary and exclusion facts.

  Summary / 结论摘要. In the candidate space of alternant frameworks with uniform Hückel
  parameters and zero overlap, the two theories compose:

  1. **Pairing = basis-change invariance.** With the change of basis `T = D` (the
     bipartition sign matrix, a symmetric involution) the conjugated Hückel pencil is the
     reflected one, `Dᵀ H D = 2α • 1 − H`. Hence the left endpoint's basis-change
     invariance of the generalized spectrum (`SYMBLK.basis_change_spectrum_invariant`)
     gives the right endpoint's pairing theorem: `c` is an orbital at `E` iff `D c` is an
     orbital at `2α − E` (`ChemRelation.pairing_of_basisChange`,
     `ChemRelation.rightPairing_of_left`).
  2. **Block decoupling of the even part.** The odd part `K = H − α • 1` only connects the
     two sublattices and anticommutes with `D`; the even part `K²` commutes with `D` and is
     block diagonal with respect to the sublattice label. The left endpoint's
     `SYMBLK.secular_block_decoupling` and `SYMBLK.block_component_definite_symmetry`
     apply to it, and composed with the right endpoint's pairing theorem they give:
     `E` is a π orbital energy iff `(E − α)²` is an eigenvalue of one of the two
     sublattice blocks of `K²` (`ChemRelation.spectrumFromSublattices`).
  3. **Boundaries.** The Hückel matrix itself is block diagonal only in the degenerate
     regime; the left endpoint's selection rule `SYMBLK.hamiltonian_block_diagonal` reaches
     the bipartition grading only in the minimal regime of one atom per sublattice
     (ethylene), because its irreducibility hypothesis fails when the irreducible
     representations occur with multiplicity (allyl); the left endpoint's overlap premise
     gap is discharged by the zero-overlap model; outside the alternant class
     (cyclopropenyl) there is no bipartition and the pairing fails.

  The theorem `ChemRelation.witness` instantiates the result on the allyl chain, and
  `ChemRelation.exclusion_point` exhibits the non-bipartite ring.

  The artifact does not claim definitional identity, model equivalence, result equivalence,
  or a derivation of one theory from the other without the stated bridge premises.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
