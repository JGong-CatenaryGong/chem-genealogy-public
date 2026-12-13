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
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Exp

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
