/-
  ChemRelation — root entry module for the relation probe between

  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (对称性匹配基的分块对角化), and
  * TH-000085 v3 "Molecular-Mechanics Force Field" (分子力学力场).

  Relation kind: `conditionalComposition`.

  The main declaration is `ChemRelation.Result` (in `Statements.lean`):
  under the explicit `ChemRelation.HarmonicBondBridge`, the right-hand
  classical MM two-atom witness (global minimum, equilibrium geometry,
  steric energy `-1`, bond force constant `1`) is combined with the
  left-hand point-group selection rule.  The symmetry-adapted bond
  force-constant matrix is block diagonal, the generalized secular
  problem decouples into irreducible-representation blocks, and the
  trivial-symmetry bond stretch eigenvalue `k = 1` is separated from the
  transverse odd zero modes.  A cross-block operator is neither
  invariant nor block diagonal, so the symmetry bridge is essential.

  The artifact does not claim model equivalence, result equivalence or a
  derivation of the force field from the quantum secular formalism.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
