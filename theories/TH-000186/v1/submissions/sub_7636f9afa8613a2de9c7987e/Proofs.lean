/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling: technical lemmas

The central algebraic fact is that the Boltzmann weight times the Metropolis
acceptance probability is symmetric:
`w_x A(x,y) = w_y A(y,x)`, where `w_x = exp(-β E_x)` and
`A(x,y) = min 1 exp(-β(E_y - E_x))`.  This is exactly the statement that the
partition function cancels in the detailed-balance ratio.
-/
import Definitions

namespace Metropolis

open scoped BigOperators

open ChemLean.Kernel

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### An elementary real lemma -/

/-- For positive `a` and `b`, `a * min 1 (b / a) = min a b`. -/
theorem mul_min_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * min 1 (b / a) = min a b := by
  rcases le_total b a with h | h
  · have hba : b / a ≤ 1 := (div_le_one ha).mpr h
    rw [min_eq_right hba, min_eq_right h]
    exact mul_div_cancel₀ b (ne_of_gt ha)
  · have hba : 1 ≤ b / a := (one_le_div ha).mpr h
    rw [min_eq_left hba, min_eq_left h, mul_one]

namespace Chain

variable (M : Chain Ω)

/-! ### The partition function cancels -/

/-- `exp(-β(E_y - E_x)) = w_y / w_x`. -/
theorem exp_neg_sub (x y : Ω) :
    Real.exp (-(M.beta * (M.energy y - M.energy x))) =
      M.weight y / M.weight x := by
  rw [show -(M.beta * (M.energy y - M.energy x)) =
      -(M.beta * M.energy y) - (-(M.beta * M.energy x)) by ring]
  rw [Real.exp_sub]
  simp [weight]

/-- The weighted acceptance probabilities balance:
`w_x A(x,y) = w_y A(y,x)`.  This is the detailed-balance ratio with the
partition function cancelled. -/
theorem weight_mul_accept_comm (x y : Ω) :
    M.weight x * M.accept x y = M.weight y * M.accept y x := by
  have hxy : M.accept x y = min 1 (M.weight y / M.weight x) := by
    unfold accept
    rw [M.exp_neg_sub x y]
  have hyx : M.accept y x = min 1 (M.weight x / M.weight y) := by
    unfold accept
    rw [M.exp_neg_sub y x]
  rw [hxy, hyx, mul_min_one_div (M.weight_pos x) (M.weight_pos y),
    mul_min_one_div (M.weight_pos y) (M.weight_pos x), min_comm]

/-- The acceptance ratio equals the Boltzmann factor
`A(x,y) / A(y,x) = exp(-β(E_y - E_x))`. -/
theorem acceptance_ratio (x y : Ω) :
    M.accept x y / M.accept y x =
      Real.exp (-(M.beta * (M.energy y - M.energy x))) := by
  have hA : M.accept y x ≠ 0 := ne_of_gt (M.accept_pos y x)
  have hw : M.weight x ≠ 0 := ne_of_gt (M.weight_pos x)
  rw [M.exp_neg_sub x y, div_eq_iff hA, div_mul_eq_mul_div₀,
    eq_div_iff hw, mul_comm (M.accept x y) (M.weight x)]
  exact M.weight_mul_accept_comm x y

/-! ### Stochasticity of the transition kernel -/

/-- The transition kernel has unit row sums. -/
theorem P_row_sum (x : Ω) : ∑ y, M.P x y = 1 := by
  have hx : x ∈ (Finset.univ : Finset Ω) := Finset.mem_univ x
  rw [← Finset.sum_erase_add _ _ hx]
  have hoff : ((Finset.univ : Finset Ω).erase x).sum (fun y => M.P x y) =
      ((Finset.univ : Finset Ω).erase x).sum (fun y => M.q x y * M.accept x y) := by
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact M.P_of_ne (Ne.symm (Finset.mem_erase.mp hy).1)
  rw [hoff, P_self]
  have hsplit : ((Finset.univ : Finset Ω).erase x).sum
        (fun y => M.q x y * M.accept x y)
      + M.q x x * M.accept x x = ∑ y, M.q x y * M.accept x y :=
    Finset.sum_erase_add _ _ hx
  rw [M.q_diag] at hsplit
  simp only [zero_mul] at hsplit
  linarith

/-! ### Detailed balance and stationarity -/

/-- Detailed balance: `π_x P_{xy} = π_y P_{yx}` for every pair of states. -/
theorem detailed_balance (x y : Ω) :
    M.pi x * M.P x y = M.pi y * M.P y x := by
  by_cases h : x = y
  · subst h
    ring
  · calc M.pi x * M.P x y
        = (M.weight x * M.accept x y) * M.q x y / M.partition := by
          rw [M.pi_eq_weight_div, M.P_of_ne h]
          ring
      _ = (M.weight y * M.accept y x) * M.q x y / M.partition := by
          rw [M.weight_mul_accept_comm]
      _ = M.pi y * M.P y x := by
          rw [M.pi_eq_weight_div, M.P_of_ne (Ne.symm h), M.q_symm y x]
          ring

/-- Stationarity of the canonical Boltzmann distribution:
`∑_x π_x P_{xy} = π_y`. -/
theorem stationary_distribution (y : Ω) :
    ∑ x, M.pi x * M.P x y = M.pi y := by
  calc ∑ x, M.pi x * M.P x y
      = ∑ x, M.pi y * M.P y x :=
        Finset.sum_congr rfl (fun x _ => M.detailed_balance x y)
    _ = M.pi y * ∑ x, M.P y x := by rw [Finset.mul_sum]
    _ = M.pi y * 1 := by rw [M.P_row_sum]
    _ = M.pi y := mul_one _

/-- The Boltzmann distribution is not uniform when two energies differ:
the stationary measure genuinely depends on the energy function. -/
theorem pi_ne_of_energy_ne {x y : Ω} (h : M.energy x ≠ M.energy y) :
    M.pi x ≠ M.pi y := by
  intro hpi
  apply h
  have hZ : M.partition ≠ 0 := M.partition_ne_zero
  have hw : M.weight x = M.weight y := by
    have h' := hpi
    rw [M.pi_eq_weight_div, M.pi_eq_weight_div, div_left_inj₀ hZ] at h'
    exact h'
  have hexp : Real.exp (-(M.beta * M.energy x)) =
      Real.exp (-(M.beta * M.energy y)) := by
    simpa [weight] using hw
  have harg : -(M.beta * M.energy x) = -(M.beta * M.energy y) :=
    Real.exp_injective hexp
  have hb : M.beta ≠ 0 := ne_of_gt M.beta_pos
  have h3 : M.beta * M.energy x = M.beta * M.energy y := by linarith
  exact mul_left_cancel₀ hb h3

/-! ### Preservation of the equilibrium distribution -/

/-- One step of the chain leaves the Boltzmann distribution invariant. -/
theorem step_pi : M.step M.pi = M.pi := by
  funext y
  exact M.stationary_distribution y

/-- Every iterate of the chain leaves the Boltzmann distribution invariant. -/
theorem step_iterate_pi (n : ℕ) : (M.step^[n]) M.pi = M.pi := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_pi]

/-- Equilibrium expectation values are invariant under the chain. -/
theorem equilibriumAverage_step (A : Ω → ℝ) :
    ∑ y, M.step M.pi y * A y = M.equilibriumAverage A := by
  rw [M.step_pi, M.equilibriumAverage_eq_sum]

end Chain

end Metropolis
