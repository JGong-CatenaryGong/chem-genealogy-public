import Proofs.Cycle

/-!
# Card-level results for the Hosoya index recurrences

This file assembles the statements of `Statements.lean` from the closed forms proved in
`Proofs/Bridge.lean` and `Proofs/Cycle.lean`:

* base cases `Z(P₀) = Z(P₁) = 1` and the empty matching counted once;
* the path recurrence `Z(Pₙ₊₂) = Z(Pₙ₊₁) + Z(Pₙ)`;
* the cycle split `Z(Cₙ) = Z(Pₙ) + Z(Pₙ₋₂)`;
* the Lucas closed form and the concrete values used as non-vacuity witnesses.
-/

namespace Hosoya

open Finset

/-! ### Fibonacci bookkeeping -/

theorem fib_succ_succ (n : ℕ) : Nat.fib (n + 1) + Nat.fib n = Nat.fib (n + 2) := by
  rw [Nat.fib_add_two (n := n), Nat.add_comm]

/-- The matching count of a chain of slots does not depend on the offset. -/
theorem chainMatchFrom_shift (a k : ℕ) : chainMatchFrom a k = chainMatchFrom 0 k := by
  rw [chainMatchFrom_eq_fib, chainMatchFrom_eq_fib]

theorem aux_pred_pred {n : ℕ} (hn : 3 ≤ n) : n - 2 - 1 = n - 3 := by omega

/-! ### Base cases -/

theorem hosoyaIndex_pathGraph_zero : hosoyaIndex (pathGraph 0) = 1 := by
  rw [hosoyaIndex_pathGraph, Nat.fib_one]

theorem hosoyaIndex_pathGraph_one : hosoyaIndex (pathGraph 1) = 1 := by
  rw [hosoyaIndex_pathGraph, show 1 + 1 = 2 from rfl, Nat.fib_two]

theorem pathBase : PathBaseStatement :=
  ⟨hosoyaIndex_pathGraph_zero, hosoyaIndex_pathGraph_one⟩

/-- The edgeless graph on `n` vertices has exactly one matching, the empty one. -/
theorem hosoyaIndex_bot (n : ℕ) : hosoyaIndex (⊥ : SimpleGraph (Fin n)) = 1 := by
  have hedge : edgePairs (⊥ : SimpleGraph (Fin n)) = ∅ := by
    rw [edgePairs_eq_edgeFinset]
    simp
  rw [hosoyaIndex, hedge, Finset.powerset_empty, Finset.filter_singleton, if_pos edgeDisjoint_empty,
    Finset.card_singleton]

theorem emptyMatching : EmptyMatchingStatement :=
  ⟨hosoyaIndex_bot 0, hosoyaIndex_bot 2⟩

/-! ### The path recurrence -/

theorem pathRecurrence : PathRecurrenceStatement := by
  intro n
  rw [hosoyaIndex_pathGraph, hosoyaIndex_pathGraph, hosoyaIndex_pathGraph,
    show n + 2 + 1 = n + 3 from by omega,
    show n + 1 + 1 = n + 2 from by omega]
  exact (fib_succ_succ (n + 1)).symm

theorem pathFib : PathFibStatement := hosoyaIndex_pathGraph

/-! ### The cycle split and the Lucas closed form -/

theorem cycleSplit : CycleSplitStatement := by
  intro n hn
  rw [hosoyaIndex_cycleGraph_eq n hn, hosoyaIndex_pathGraph_eq, hosoyaIndex_pathGraph_eq,
    chainMatchFrom_shift 1 (n - 3), aux_pred_pred hn]

theorem cycleLucas : CycleLucasStatement := hosoyaIndex_cycleGraph_lucas

/-! ### Non-vacuity witnesses -/

theorem nontriviality : NontrivialityStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Hosoya
