/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling: statements

Main results:
* `Metropolis.Chain.detailed_balance` — `π_x P_{xy} = π_y P_{yx}`;
* `Metropolis.Chain.stationary_distribution` — `∑_x π_x P_{xy} = π_y`;
* `Metropolis.metropolis_stationary` — the bundled correctness statement;
* `Metropolis.exists_nonuniform_stationary` — non-vacuity/non-triviality check.
-/
import Proofs

namespace Metropolis

open scoped BigOperators

open ChemLean.Kernel

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Bundled correctness of the Metropolis construction: the canonical
Boltzmann distribution `π` is a probability distribution, the transition
kernel is stochastic, detailed balance holds, and `π` is stationary. -/
theorem metropolis_stationary (M : Chain Ω) :
    (∀ x y, M.pi x * M.P x y = M.pi y * M.P y x) ∧
      (∀ y, ∑ x, M.pi x * M.P x y = M.pi y) ∧
      (∀ x, 0 < M.pi x) ∧ (∑ x, M.pi x = 1) ∧
      (∀ x, ∑ y, M.P x y = 1) :=
  ⟨M.detailed_balance, M.stationary_distribution, M.pi_pos,
    M.sum_pi_eq_one, M.P_row_sum⟩

/-- Equilibrium expectation values are invariant under every iterate of the
chain: starting from `π`, the empirical average of any observable has the same
mean at every time. -/
theorem equilibrium_marginal_iterate (M : Chain Ω) (n : ℕ) (A : Ω → ℝ) :
    ∑ y, ((M.step^[n]) M.pi) y * A y = M.equilibriumAverage A := by
  rw [M.step_iterate_pi, M.equilibriumAverage_eq_sum]

/-! ### A concrete two-state chain (non-vacuity check) -/

/-- The two-state chain on `Bool` with energies `0` and `1`, inverse
temperature `β = 1`, and the deterministic swap proposal. -/
def boolChain : Chain Bool where
  energy := fun b => if b then 1 else 0
  beta := 1
  beta_pos := one_pos
  nonempty := ⟨false⟩
  q := fun x y => if x = y then 0 else 1
  q_symm := by
    intro x y
    by_cases h : x = y
    · subst h
      simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  q_diag := by
    intro x
    simp
  q_nonneg := by
    intro x y
    by_cases h : x = y <;> simp [h]
  q_sum_eq_one := by
    intro x
    cases x <;> simp

/-- The two-state chain really moves: the transition probability from `false`
to `true` is positive. -/
theorem boolChain_P_pos : 0 < boolChain.P false true := by
  have h : (false : Bool) ≠ true := by decide
  rw [Chain.P_of_ne boolChain h]
  exact mul_pos (by simp [boolChain]) (boolChain.accept_pos false true)

/-- Non-triviality: the Metropolis chain is not vacuous.  There exists a
two-state chain whose stationary distribution is *not* uniform, because the two
states have different energies. -/
theorem exists_nonuniform_stationary :
    ∃ M : Chain Bool, M.pi false ≠ M.pi true :=
  ⟨boolChain, boolChain.pi_ne_of_energy_ne (by simp [boolChain])⟩

end Metropolis
