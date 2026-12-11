import Definitions
import Proofs

/-!
# Russell–Saunders term structure: the packaged statement

`LS.Result tL tS` collects the LS-coupling degeneracy identity for a term with doubled
orbital and spin angular momenta `tL = 2L`, `tS = 2S`: the uncoupled magnetic-state count
`(2L+1)(2S+1)`, the number `2 min(L,S) + 1` of allowed `J` values, and the kernel
partition-function bridge at `β = 1`.
-/

namespace LS

/-- Bundled statement: recoupling preserves the number of magnetic states, the number of
allowed `J` values is `2 min(L,S) + 1`, and the kernel ensemble partition function of the
term reproduces the recoupled sum. -/
def Result (tL tS : ℕ) : Prop :=
  coupledDimension tL tS = termDimension tL tS ∧
  (JValues tL tS).card = Nat.min tL tS + 1 ∧
  (termLevels tL tS).partitionFunction = (coupledDimension tL tS : ℝ)

/-- The bundled statement holds for every pair of doubled angular momenta. -/
theorem Result_proof (tL tS : ℕ) : Result tL tS :=
  ⟨sum_identity tL tS, jCard tL tS, partition_eq_coupled tL tS⟩

end LS
