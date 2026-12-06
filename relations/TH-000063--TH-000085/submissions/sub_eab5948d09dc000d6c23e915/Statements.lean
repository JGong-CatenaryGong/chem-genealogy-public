/-
  ChemRelation — Statements.

  Main relation declaration `ChemRelation.Result` and the nonempty
  concrete witness, plus the compatibility-boundary exclusion facts.

  Relation kind: `conditionalComposition`.  Under the explicit
  `HarmonicBondBridge` (the right-hand harmonic bond term is the
  quadratic profile `½ k u²` along the bond stretch, with the left-hand
  force-constant operator `bondK k`), the right-hand classical MM
  two-atom witness supplies an equilibrium geometry and a positive bond
  force constant `k = 1`, and the left-hand point-group selection rule
  supplies block diagonalization and decoupling of the symmetry-adapted
  secular problem.  The composition yields a trivial-symmetry
  bond-stretch eigenvalue `k` and transverse odd zero modes, with every
  full eigenvector decomposed into definite-symmetry components.

  The artifact does not claim model equivalence, result equivalence or a
  derivation of the force field from the quantum secular formalism.  It
  proves only the conditional composition stated above; all bridge
  premises are explicit fields of `HarmonicBondBridge`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix
open scoped BigOperators

/-- The bundled relation conclusion, conditional on the explicit
    harmonic bond bridge `B`: right-hand MM equilibrium data, the
    bridge's force constant and radial profile, and left-hand
    symmetry-adapted block decoupling. -/
structure RelationResult (B : HarmonicBondBridge MM.Examples.ff2 (0, 1)) : Prop where
  stericEnergy_eq : MM.stericEnergy MM.Examples.ff2 MM.Examples.x2 = -1
  global_min : ∀ y : MM.Pos (Fin 2),
    MM.stericEnergy MM.Examples.ff2 MM.Examples.x2 ≤ MM.stericEnergy MM.Examples.ff2 y
  equilibrium : MM.IsEquilibriumGeometry MM.Examples.ff2 MM.Examples.x2
  bondK_eq_one : B.k = 1
  bondTerm_radial : ∀ (x : MM.Pos (Fin 2)) (u : ℝ),
    dist (x 0) (x 1) = MM.Examples.ff2.bondR0 (0, 1) + u →
    MM.bondTerm MM.Examples.ff2 x (0, 1) = (1 / 2 : ℝ) * B.k * u ^ 2
  invariant : SYMBLK.IsPointGroupInvariant rho (bondK B.k)
  blockDiagonal : SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1) (bondMatrix B.k)
  decoupling : ∀ μ : ℝ,
    (∃ c : (Σ s : Block, Local s) → ℝ,
        SYMBLK.IsGenEigenpair (bondMatrix B.k)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c μ) ↔
      ∃ s : Block, ∃ cs : {i // (fun q : Σ s : Block, Local s => q.1) i = s} → ℝ,
        SYMBLK.IsGenEigenpair
          (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix B.k) s)
          (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
            (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s) cs μ
  trivialEigen : ∃ c : (Σ s : Block, Local s) → ℝ,
    SYMBLK.IsGenEigenpair (bondMatrix B.k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c B.k
  oddEigen : ∃ c : (Σ s : Block, Local s) → ℝ,
    SYMBLK.IsGenEigenpair (bondMatrix B.k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c 0
  definiteSymmetry : ∀ {c : (Σ s : Block, Local s) → ℝ} {μ : ℝ},
    SYMBLK.IsGenEigenpair (bondMatrix B.k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c μ →
    ∀ s : Block, (fun j : {i // (fun q : Σ s : Block, Local s => q.1) i = s} => c j.1) = 0 ∨
      SYMBLK.IsGenEigenpair
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix B.k) s)
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s)
        (fun j => c j.1) μ
  crossNotInvariant : ¬ SYMBLK.IsPointGroupInvariant rho crossOp
  crossNotBlockDiagonal :
    ¬ SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1) crossMatrix

/-- **Main declaration `ChemRelation.Result`.**  For any explicit harmonic
    bond bridge `B` of the right-hand two-atom MM witness: the reference
    geometry is a global minimum and an equilibrium geometry with steric
    energy `-1`; the bond force constant is `B.k = 1`; the left-hand
    point-group selection rule makes the symmetry-adapted bond
    force-constant matrix block diagonal and splits the generalized
    secular problem into irreducible-representation blocks, with a
    trivial-symmetry stretch eigenvalue `B.k` and transverse odd zero
    modes; every full eigenvector has definite symmetry components.  A
    cross-block operator violates both invariance and block diagonality,
    so the bridge hypothesis is essential. -/
theorem Result (B : HarmonicBondBridge MM.Examples.ff2 (0, 1)) : RelationResult B where
  stericEnergy_eq := MM.Examples.twoAtom_stericEnergy
  global_min := MM.Examples.twoAtom_isGlobalMin
  equilibrium := MM.Examples.twoAtom_isEquilibrium
  bondK_eq_one := B.k_eq.trans k0_eq_one
  bondTerm_radial := fun x u h => B.radial_profile x u h
  invariant := bondK_invariant B.k
  blockDiagonal := bondMatrix_blockDiagonal B.k
  decoupling := bondMatrix_decoupling B.k
  trivialEigen := ⟨_, bondMatrix_eigen_trivial B.k⟩
  oddEigen := ⟨_, bondMatrix_eigen_oddY B.k⟩
  definiteSymmetry := fun h => bondMatrix_definite_symmetry B.k h
  crossNotInvariant := cross_not_invariant
  crossNotBlockDiagonal := cross_not_blockDiagonal

/-- Nonempty concrete witness: the bridge instance `bridge0` and the
    main conditional result instantiated at it. -/
theorem witness : RelationResult bridge0 := Result bridge0

/-- **Compatibility boundary / exclusion facts.**  Without point-group
    invariance the block-diagonal conclusion can fail: the explicit
    cross-block operator `crossOp` is neither invariant nor block
    diagonal.  This shows that the bridge's symmetry hypothesis is not
    vacuous. -/
theorem compatibility_boundary :
    (¬ SYMBLK.IsPointGroupInvariant rho crossOp) ∧
      (¬ SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1) crossMatrix) :=
  ⟨cross_not_invariant, cross_not_blockDiagonal⟩

end ChemRelation
