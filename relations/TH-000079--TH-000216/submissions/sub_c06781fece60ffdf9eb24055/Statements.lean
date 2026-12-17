import Definitions

/-!
# ChemRelation — statements

The relation is a conditional composition: every open-chain Hückel eigenmode is
a normalized trial vector for the finite-dimensional Rayleigh–Ritz inequality
of the selected-CI theory. Consequently the full-space variational infimum is
bounded above by every Hückel orbital energy, and hence by the infimum of the
chain spectrum.
-/

noncomputable section

namespace ChemRelation

open HMOSPEC SCI
open scoped BigOperators

/-- Every transported open-chain Hückel eigenmode has unit squared norm. -/
def chainModeNormStatement : Prop :=
  ∀ (N : ℕ) (j : Fin N), ‖chainMode (N := N) j‖ ^ 2 = 1

/-- The Rayleigh quotient of a transported Hückel eigenmode is its Hückel
orbital energy. -/
def chainModeRayleighStatement : Prop :=
  ∀ (N : ℕ) (α β : ℝ) (j : Fin N),
    (chainEuclidOp α β N).rayleighQuotient (chainMode (N := N) j) =
      chainEnergy α β j

/-- Selected-CI variational comparison specialized to a Hückel chain trial
mode: the full-space Rayleigh infimum is at most every Hückel orbital energy. -/
def chainVariationalBoundStatement : Prop :=
  ∀ (n : ℕ) (α β : ℝ) (j : Fin (n + 1)),
    (⨅ x : {x : EuclideanSpace ℝ (Fin (n + 1)) // x ≠ 0},
      (chainEuclidOp α β (n + 1)).rayleighQuotient
        (x : EuclideanSpace ℝ (Fin (n + 1))))
    ≤ chainEnergy α β j

/-- The same bound optimized over all open-chain agents: the variational
infimum is at most the infimum of the Hückel chain spectrum. -/
def chainBestBoundStatement : Prop :=
  ∀ (n : ℕ) (α β : ℝ),
    (⨅ x : {x : EuclideanSpace ℝ (Fin (n + 1)) // x ≠ 0},
      (chainEuclidOp α β (n + 1)).rayleighQuotient
        (x : EuclideanSpace ℝ (Fin (n + 1))))
    ≤ ⨅ j : Fin (n + 1), chainEnergy α β j

/-- Concrete non-vacuous witness for a two-site chain: the two Hückel modes are
nonzero trial vectors with Rayleigh values `1` and `-1` at `α=0, β=1`, and the
full-space infimum is at most `-1 < 1`. -/
def witnessStatement : Prop :=
  chainMode (N := 2) (0 : Fin 2) ≠ 0 ∧
  chainMode (N := 2) (1 : Fin 2) ≠ 0 ∧
  chainEnergy 0 1 (0 : Fin 2) = 1 ∧
  chainEnergy 0 1 (1 : Fin 2) = -1 ∧
  (⨅ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0},
      (chainEuclidOp 0 1 2).rayleighQuotient x) ≤ -1 ∧
  (⨅ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0},
      (chainEuclidOp 0 1 2).rayleighQuotient x) < 1

/-- Composite relation result. -/
def ResultStatement : Prop :=
  chainModeNormStatement ∧ chainModeRayleighStatement ∧
    chainVariationalBoundStatement ∧ chainBestBoundStatement

end ChemRelation
