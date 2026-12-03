/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proof aggregator.

  * `Proofs.Group` — the group-theoretic selection rule: an invariant operator has vanishing
    matrix elements between inequivalent irreducible representations (Schur's lemma).
  * `Proofs.Matrix` — block-diagonal matrix algebra: the secular problem decouples into
    symmetry blocks, block components carry definite labels, and the generalized spectrum is
    invariant under an invertible change of basis.
  * `Proofs.Bridge` — block diagonalization of an invariant operator's matrix in a
    symmetry-adapted basis, and the kernel interface instantiations
    (`ChemLean.Kernel.SymmetryAction`, `ChemLean.Kernel.SelectionRuleInterface`).
-/
import Proofs.Group
import Proofs.Matrix
import Proofs.Bridge
