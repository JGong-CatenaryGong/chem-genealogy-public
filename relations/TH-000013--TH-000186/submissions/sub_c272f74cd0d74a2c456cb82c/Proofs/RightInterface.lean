/-
  Proofs/RightInterface.lean — interface copy of theory TH-000186
  theory_no: TH-000186
  version: 1
  submission_id: sub_7636f9afa8613a2de9c7987e
  Namespace: Metropolis
  Content copied verbatim from the accepted formalization
  (Definitions, Proofs, Statements, Theory); declaration names and
  signatures are unchanged.  Only the local module `import` lines were
  replaced by a single top-of-file import block.
-/
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Exp

/- ===== source: Definitions.lean ===== -/
/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling: definitions

This file sets up the finite-state Metropolis chain with a symmetric proposal
kernel and the canonical Boltzmann distribution as target measure.  The
Boltzmann ensemble is built on top of the shared kernel structure
`ChemLean.Kernel.DiscreteEnsemble`, so that the partition function and the
normalized probabilities are reused rather than redefined.

Energies are real numbers in coherent SI units (joule) and the inverse
temperature `β` is a real number in inverse joule; `β = (k_B T)⁻¹`.
-/

namespace Metropolis

open scoped BigOperators

open ChemLean.Kernel

variable {Ω : Type*}

/-- A finite-state Metropolis chain with symmetric proposal kernel.

Fields:
* `energy` : configurational energy `E_x` (joule, coherent SI);
* `beta` : inverse temperature `β = (k_B T)⁻¹` (inverse joule), with `beta_pos : 0 < β`;
* `nonempty` : the configuration space is nonempty (needed for `Z > 0`);
* `q` : symmetric proposal probability `q_{xy}` with `q_{xy} = q_{yx}`,
  `q_{xx} = 0`, `q_{xy} ≥ 0` and `∑_y q_{xy} = 1`. -/
structure Chain (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  energy : Ω → ℝ
  beta : ℝ
  beta_pos : 0 < beta
  nonempty : Nonempty Ω
  q : Ω → Ω → ℝ
  q_symm : ∀ x y, q x y = q y x
  q_diag : ∀ x, q x x = 0
  q_nonneg : ∀ x y, 0 ≤ q x y
  q_sum_eq_one : ∀ x, ∑ y, q x y = 1

namespace Chain

variable [Fintype Ω] [DecidableEq Ω]

/-! ### The canonical Boltzmann ensemble -/

/-- The canonical Boltzmann ensemble carried by the chain, with unit
degeneracies, reusing the kernel `DiscreteEnsemble` interface. -/
noncomputable def ensemble (M : Chain Ω) : DiscreteEnsemble Ω where
  energy := M.energy
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := M.beta
  beta_pos := M.beta_pos
  nonempty := M.nonempty

/-- Unnormalized Boltzmann weight `w_x = exp(-β E_x)`. -/
noncomputable def weight (M : Chain Ω) (x : Ω) : ℝ :=
  Real.exp (-(M.beta * M.energy x))

/-- Canonical partition function `Z = ∑_x exp(-β E_x)`. -/
noncomputable def partition (M : Chain Ω) : ℝ :=
  ∑ x, M.weight x

theorem weight_pos (M : Chain Ω) (x : Ω) : 0 < M.weight x :=
  Real.exp_pos _

theorem partition_pos (M : Chain Ω) : 0 < M.partition := by
  unfold partition
  exact Finset.sum_pos (fun x _ => M.weight_pos x)
    (Finset.univ_nonempty_iff.mpr M.nonempty)

theorem partition_ne_zero (M : Chain Ω) : M.partition ≠ 0 :=
  ne_of_gt M.partition_pos

theorem ensemble_partition_eq (M : Chain Ω) :
    M.ensemble.partitionFunction = M.partition := by
  simp [DiscreteEnsemble.partitionFunction, DiscreteEnsemble.boltzmannWeight,
    ensemble, weight, partition]

/-- Canonical Boltzmann probability `π_x = Z⁻¹ exp(-β E_x)`. -/
noncomputable def pi (M : Chain Ω) (x : Ω) : ℝ :=
  M.ensemble.prob x

theorem pi_eq_weight_div (M : Chain Ω) (x : Ω) :
    M.pi x = M.weight x / M.partition := by
  have h1 : M.ensemble.boltzmannWeight x = Real.exp (-(M.beta * M.energy x)) := by
    simp [DiscreteEnsemble.boltzmannWeight, ensemble, weight]
  have h2 : M.ensemble.partitionFunction = M.partition := M.ensemble_partition_eq
  simp only [pi, DiscreteEnsemble.prob]
  rw [h1, h2]
  simp [weight]

theorem pi_pos (M : Chain Ω) (x : Ω) : 0 < M.pi x :=
  M.ensemble.prob_pos x

theorem sum_pi_eq_one (M : Chain Ω) : ∑ x, M.pi x = 1 :=
  DiscreteEnsemble.sum_prob_eq_one M.ensemble

/-! ### Acceptance probability and transition kernel -/

/-- Metropolis acceptance probability `A(x,y) = min 1 exp(-β(E_y - E_x))`. -/
noncomputable def accept (M : Chain Ω) (x y : Ω) : ℝ :=
  min 1 (Real.exp (-(M.beta * (M.energy y - M.energy x))))

theorem accept_pos (M : Chain Ω) (x y : Ω) : 0 < M.accept x y :=
  lt_min zero_lt_one (Real.exp_pos _)

theorem accept_le_one (M : Chain Ω) (x y : Ω) : M.accept x y ≤ 1 :=
  min_le_left _ _

theorem accept_nonneg (M : Chain Ω) (x y : Ω) : 0 ≤ M.accept x y :=
  le_of_lt (M.accept_pos x y)

/-- Metropolis transition probability: `P_{xy} = q_{xy} A(x,y)` for `y ≠ x`
and `P_{xx} = 1 - ∑_{z ≠ x} q_{xz} A(x,z)` (written here as a sum over all
`z`, which is the same because `q_{xx} = 0`). -/
noncomputable def P (M : Chain Ω) (x y : Ω) : ℝ :=
  if x = y then 1 - ∑ z, M.q x z * M.accept x z else M.q x y * M.accept x y

theorem P_self (M : Chain Ω) (x : Ω) :
    M.P x x = 1 - ∑ z, M.q x z * M.accept x z :=
  if_pos rfl

theorem P_of_ne (M : Chain Ω) {x y : Ω} (h : x ≠ y) :
    M.P x y = M.q x y * M.accept x y :=
  if_neg h

theorem P_nonneg (M : Chain Ω) (x y : Ω) : 0 ≤ M.P x y := by
  by_cases h : x = y
  · subst h
    rw [P_self]
    refine sub_nonneg.mpr ?_
    calc ∑ z, M.q x z * M.accept x z
        ≤ ∑ z, M.q x z * 1 := by
          refine Finset.sum_le_sum ?_
          intro z _
          exact mul_le_mul_of_nonneg_left (M.accept_le_one x z) (M.q_nonneg x z)
      _ = ∑ z, M.q x z := by simp
      _ = 1 := M.q_sum_eq_one x
  · rw [P_of_ne M h]
    exact mul_nonneg (M.q_nonneg x y) (M.accept_nonneg x y)

/-- One step of the chain acting on a probability vector. -/
noncomputable def step (M : Chain Ω) (μ : Ω → ℝ) : Ω → ℝ :=
  fun y => ∑ x, μ x * M.P x y

/-- Equilibrium expectation value of an observable, reusing the kernel
ensemble average. -/
noncomputable def equilibriumAverage (M : Chain Ω) (A : Ω → ℝ) : ℝ :=
  M.ensemble.ensembleAverage A

theorem equilibriumAverage_eq_sum (M : Chain Ω) (A : Ω → ℝ) :
    M.equilibriumAverage A = ∑ x, M.pi x * A x := by
  simp [equilibriumAverage, DiscreteEnsemble.ensembleAverage, pi]

end Chain

end Metropolis

/- ===== source: Proofs.lean ===== -/
/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling: technical lemmas

The central algebraic fact is that the Boltzmann weight times the Metropolis
acceptance probability is symmetric:
`w_x A(x,y) = w_y A(y,x)`, where `w_x = exp(-β E_x)` and
`A(x,y) = min 1 exp(-β(E_y - E_x))`.  This is exactly the statement that the
partition function cancels in the detailed-balance ratio.
-/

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

/- ===== source: Statements.lean ===== -/
/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling: statements

Main results:
* `Metropolis.Chain.detailed_balance` — `π_x P_{xy} = π_y P_{yx}`;
* `Metropolis.Chain.stationary_distribution` — `∑_x π_x P_{xy} = π_y`;
* `Metropolis.metropolis_stationary` — the bundled correctness statement;
* `Metropolis.exists_nonuniform_stationary` — non-vacuity/non-triviality check.
-/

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

/- ===== source: Theory.lean ===== -/
/-
Copyright: ChemLean formalization task TH-000186.

# Metropolis canonical sampling and detailed balance

Entry module of the formalization.  The theory formalizes the finite-state
Metropolis algorithm with a symmetric proposal kernel and proves that the
canonical Boltzmann distribution `π_x = Z⁻¹ exp(-β E_x)` satisfies detailed
balance `π_x P_{xy} = π_y P_{yx}` and is stationary, without ever needing the
numerical value of the partition function `Z`.
-/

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
