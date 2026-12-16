/-
Proof layer and audit trail for the Slater–Condon ↔ hydrogenic-spectrum
relation package (`ChemRelation`).

`Statements.lean` contains the proofs of the individual relation claims.  This
module adds the non-vacuity witness and direct projections of the bundled
`ChemRelation.Result`, followed by `#print axioms` checks.
-/
import Statements

namespace ChemRelation

noncomputable section

/-- The bridge model is inhabited: the canonical embedding at any parameter
tuple gives a `HydrogenicShellEmbedding`. -/
theorem nonempty_hydrogenicShellEmbedding : Nonempty HydrogenicShellEmbedding :=
  ⟨canonicalEmbedding 1 1 1 1 1⟩

/-- Projection of the main result: the SCOND diagonal rule on a singleton is
the hydrogenic level `E_n`. -/
theorem result_diagonal (E : HydrogenicShellEmbedding) (p : ShellIndex E.n) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet p) =
      HEN.levelEnergy E.mu E.me E.Z E.ER E.n :=
  Result.diagonal_composition E p

/-- Projection of the main result: the one-electron block is scalar `E_n I`. -/
theorem result_one_electron_block (E : HydrogenicShellEmbedding) (p q : ShellIndex E.n) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet q) =
      if p = q then HEN.levelEnergy E.mu E.me E.Z E.ER E.n else 0 :=
  Result.one_electron_block_scalar E p q

/-- Projection of the main result: the spin-orbital count is `2 n²` and the
spin-free count is `n²`. -/
theorem result_counts (n : ℕ) :
    Fintype.card (ShellIndex n) = 2 * n ^ 2 ∧
      Fintype.card (Fin (HEN.degeneracy n)) = n ^ 2 := by
  refine ⟨?_, Result.spin_free_cardinality n⟩
  change Fintype.card (Fin (HEN.degeneracyWithSpin n)) = 2 * n ^ 2
  rw [Fintype.card_fin]
  exact HEN.spin_degeneracy_eq n

/-- Projection of the main result: the two-electron SCOND boundary differs
from a single hydrogenic level. -/
theorem result_boundary :
    SCOND.me pairH2 pairW2 ({0, 1} : Finset (Fin 2)) {0, 1} = 0 ∧
      HEN.levelEnergy 1 1 1 1 1 = -1 :=
  Result.many_electron_boundary

/-- Projection of the concrete witness. -/
theorem result_witness :
    HEN.levelEnergy 1 1 1 1 1 = -1 ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1)
        (singletonDet witness0) (singletonDet witness0) = -1 ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1)
        (singletonDet witness0) (singletonDet witness1) = 0 := by
  exact ⟨Result.witness_level, witness.2.2.1, witness.2.2.2⟩

end

end ChemRelation

#print axioms ChemRelation.Result
#print axioms ChemRelation.result_diagonal
#print axioms ChemRelation.result_one_electron_block
#print axioms ChemRelation.result_counts
#print axioms ChemRelation.result_boundary
#print axioms ChemRelation.result_witness
#print axioms ChemRelation.nonempty_hydrogenicShellEmbedding