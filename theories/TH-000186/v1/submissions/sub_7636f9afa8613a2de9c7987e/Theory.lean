/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling and detailed balance

Entry module of the formalization.  The theory formalizes the finite-state
Metropolis algorithm with a symmetric proposal kernel and proves that the
canonical Boltzmann distribution `π_x = Z⁻¹ exp(-β E_x)` satisfies detailed
balance `π_x P_{xy} = π_y P_{yx}` and is stationary, without ever needing the
numerical value of the partition function `Z`.
-/
import Definitions
import Proofs
import Statements

namespace Metropolis

open scoped BigOperators

open ChemLean.Kernel

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The full content of the theory, in one place: for a finite Metropolis chain
with symmetric proposals and acceptance `min 1 exp(-β(E_y - E_x))`, the
canonical Boltzmann distribution is a strictly positive probability vector that
satisfies detailed balance and is stationary for the chain, and every iterate of
the chain preserves it. -/
theorem metropolis_canonical (M : Chain Ω) :
    (∀ x y, M.pi x * M.P x y = M.pi y * M.P y x) ∧
      (∀ y, ∑ x, M.pi x * M.P x y = M.pi y) ∧
      (∀ x, 0 < M.pi x) ∧ (∑ x, M.pi x = 1) ∧
      (∀ x, ∑ y, M.P x y = 1) ∧
      (∀ n, (M.step^[n]) M.pi = M.pi) :=
  ⟨M.detailed_balance, M.stationary_distribution, M.pi_pos, M.sum_pi_eq_one,
    M.P_row_sum, M.step_iterate_pi⟩

end Metropolis
