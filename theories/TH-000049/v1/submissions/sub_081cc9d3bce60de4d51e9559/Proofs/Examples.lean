/-
  Theory TH-000049 — Variational Theorem (变分定理)
  Non-triviality checks on a concrete discrete Hamiltonian.

  The abstract spectral model of `Definitions.lean` is instantiated on the
  separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ with the identity
  Hilbert basis and the eigenvalue sequence $\varepsilon_n = n$. This gives a
  concrete, non-degenerate Hamiltonian whose ground-state energy is $0$.

  The checks below witness that the main statements are not vacuous:
  * the model is inhabited by normalized, well-behaved states;
  * the upper bound $E_0 \le E_\varphi$ is attained by the ground state
    ($E_\varphi = E_0 = 0$) and is strict for the first excited state
    ($E_\varphi = 1 > 0$);
  * both sides of the equality clause are true for the ground state and
    both are false for the excited state;
  * the non-degeneracy hypothesis of the corollary holds for this model.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Proofs.Spectral
import Statements

open scoped InnerProductSpace ENNReal

namespace Variational
namespace Examples

open SpectralHamiltonian

/-- The identity Hilbert basis of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def stdBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- The standard discrete Hamiltonian: the identity basis with eigenvalues
$\varepsilon_n = n$, so the ground-state energy is $0$. -/
noncomputable def stdHam : SpectralHamiltonian (lp (fun _ : ℕ => ℂ) 2) where
  basis := stdBasis
  energy := fun n => (n : ℝ)
  ground_le := fun n => by simp

/-- Eigenvalues of the standard Hamiltonian: $\varepsilon_n = n$. -/
theorem stdEnergy (n : ℕ) : stdHam.energy n = (n : ℝ) := rfl

/-- Expansion coefficients of the ground-state basis vector
$\psi_0$: $c_0 = 1$ and $c_n = 0$ for $n \ne 0$. -/
theorem stdCoeffGround (n : ℕ) :
    stdHam.coeff (stdBasis 0) n = if n = 0 then (1 : ℂ) else 0 := by
  rw [SpectralHamiltonian.coeff, HilbertBasis.repr_apply_apply,
    show stdHam.basis = stdBasis from rfl]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, stdBasis.orthonormal.1 0]
    norm_num
  · rw [if_neg hn, stdBasis.orthonormal.2 hn]

/-- Expansion coefficients of the first excited basis vector
$\psi_1$: $c_1 = 1$ and $c_n = 0$ for $n \ne 1$. -/
theorem stdCoeffExcited (n : ℕ) :
    stdHam.coeff (stdBasis 1) n = if n = 1 then (1 : ℂ) else 0 := by
  rw [SpectralHamiltonian.coeff, HilbertBasis.repr_apply_apply,
    show stdHam.basis = stdBasis from rfl]
  by_cases hn : n = 1
  · subst hn
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, stdBasis.orthonormal.1 1]
    norm_num
  · rw [if_neg hn, stdBasis.orthonormal.2 hn]

/-- The spectral summand of $\psi_0$ vanishes identically. -/
theorem stdTermGround :
    (fun n => ‖stdHam.coeff (stdBasis 0) n‖ ^ 2 * stdHam.energy n) = fun _ => 0 := by
  have henergy : stdHam.energy = fun n : ℕ => (n : ℝ) := rfl
  rw [henergy]
  funext n
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [stdCoeffGround n, if_neg hn]
    simp

/-- The spectral summand of $\psi_1$ is the indicator of $n = 1$. -/
theorem stdTermExcited :
    (fun n => ‖stdHam.coeff (stdBasis 1) n‖ ^ 2 * stdHam.energy n) =
      fun n => if n = 1 then (1 : ℝ) else 0 := by
  have henergy : stdHam.energy = fun n : ℕ => (n : ℝ) := rfl
  rw [henergy]
  funext n
  by_cases hn : n = 1
  · subst hn
    rw [stdCoeffExcited 1, if_pos rfl]
    norm_num
  · rw [stdCoeffExcited n, if_neg hn]
    simp [hn]

/-- The variational integral of the ground state equals the ground-state
energy: $E_{\psi_0} = \varepsilon_0 = 0$. -/
theorem stdExpectationGround : stdHam.energyExpectation (stdBasis 0) = 0 := by
  rw [SpectralHamiltonian.energyExpectation, stdTermGround]
  simp

/-- The variational integral of the first excited state equals
$\varepsilon_1 = 1$. -/
theorem stdExpectationExcited : stdHam.energyExpectation (stdBasis 1) = 1 := by
  rw [SpectralHamiltonian.energyExpectation, stdTermExcited]
  rw [tsum_eq_single 1 (fun n hn => by simp [hn])]
  simp

/-- The ground state is well-behaved. -/
theorem stdWellBehavedGround : stdHam.IsWellBehaved (stdBasis 0) := by
  rw [SpectralHamiltonian.IsWellBehaved, stdTermGround]
  exact summable_zero

/-- The first excited state is well-behaved. -/
theorem stdWellBehavedExcited : stdHam.IsWellBehaved (stdBasis 1) := by
  rw [SpectralHamiltonian.IsWellBehaved, stdTermExcited]
  exact summable_of_ne_finset_zero (s := {1}) fun n hn => by
    simp only [Finset.mem_singleton] at hn
    simp [hn]

/-- $\psi_0$ is a ground-state eigenfunction (no excited components). -/
theorem stdGroundStateEigenfunction :
    stdHam.IsGroundStateEigenfunction (stdBasis 0) := by
  intro n hn
  rw [stdCoeffGround n]
  by_cases hn0 : n = 0
  · subst hn0
    exact absurd rfl hn
  · rw [if_neg hn0]

/-- $\psi_1$ is not a ground-state eigenfunction. -/
theorem stdExcitedNotGroundStateEigenfunction :
    ¬ stdHam.IsGroundStateEigenfunction (stdBasis 1) := by
  intro h
  have hne : stdHam.energy 1 ≠ stdHam.energy 0 := by
    rw [stdEnergy, stdEnergy]
    norm_num
  have h1 := h 1 hne
  rw [stdCoeffExcited 1, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The standard Hamiltonian has a non-degenerate ground state:
$\varepsilon_n = \varepsilon_0$ forces $n = 0$. -/
theorem stdNondegenerate :
    ∀ n, stdHam.energy n = stdHam.energy 0 → n = 0 := by
  intro n hn
  rw [stdEnergy, stdEnergy] at hn
  exact_mod_cast hn

/-! ### Non-triviality checks required by the formalization discipline -/

/-- **Model inhabited.** There is a concrete spectral Hamiltonian
(infinite-dimensional, non-degenerate) together with a normalized trial state
satisfying the well-behavedness hypothesis; the variational integral is
finite and equals the ground-state energy. -/
theorem nontrivial_model_inhabited :
    ∃ φ : lp (fun _ : ℕ => ℂ) 2,
      ‖φ‖ = 1 ∧ stdHam.IsWellBehaved φ ∧
        stdHam.energyExpectation φ = stdHam.energy 0 :=
  ⟨stdBasis 0, stdBasis.orthonormal.1 0, stdWellBehavedGround, by
    rw [stdExpectationGround, stdEnergy]
    simp⟩

/-- **Main upper bound is attained.** The ground state saturates the
variational bound: $E_{\psi_0} = \varepsilon_0$. -/
theorem nontrivial_upper_bound_attained :
    stdHam.energy 0 ≤ stdHam.energyExpectation (stdBasis 0) ∧
      stdHam.energyExpectation (stdBasis 0) = stdHam.energy 0 :=
  ⟨SpectralHamiltonian.variational_upper_bound stdHam (stdBasis 0)
      (stdBasis.orthonormal.1 0) stdWellBehavedGround,
    by rw [stdExpectationGround, stdEnergy]; simp⟩

/-- **Main upper bound is strict for an excited state.**
$E_{\psi_1} = 1 > 0 = \varepsilon_0$: the bound is not an equality for all
trial states. -/
theorem nontrivial_upper_bound_strict :
    stdHam.energy 0 < stdHam.energyExpectation (stdBasis 1) := by
  rw [stdExpectationExcited, stdEnergy]
  norm_num

/-- **Equality clause is non-vacuous in both directions.** For the ground
state both sides of `variational_eq_iff` are true; for the first excited
state both sides are false. -/
theorem nontrivial_equality_iff :
    (stdHam.energyExpectation (stdBasis 0) = stdHam.energy 0 ∧
        stdHam.IsGroundStateEigenfunction (stdBasis 0)) ∧
      (stdHam.energyExpectation (stdBasis 1) ≠ stdHam.energy 0 ∧
        ¬ stdHam.IsGroundStateEigenfunction (stdBasis 1)) := by
  refine ⟨⟨?_, stdGroundStateEigenfunction⟩, ?_, stdExcitedNotGroundStateEigenfunction⟩
  · rw [stdExpectationGround, stdEnergy]
    simp
  · rw [stdExpectationExcited, stdEnergy]
    norm_num

/-- **Non-degenerate corollary instantiated.** For the standard Hamiltonian,
equality holds exactly for the ground-state ray:
$\varphi = c\,\psi_0$ with $|c| = 1$. -/
theorem standard_variational_eq_iff_nondegenerate :
    stdHam.energyExpectation (stdBasis 0) = stdHam.energy 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ stdBasis 0 = c • stdBasis 0 := by
  have h := SpectralHamiltonian.variational_eq_iff_nondegenerate stdHam (stdBasis 0)
    stdNondegenerate (stdBasis.orthonormal.1 0) stdWellBehavedGround
  simpa [show stdHam.basis = stdBasis from rfl] using h

/-- **Non-degenerate corollary is non-vacuous.** The standard Hamiltonian is
non-degenerate, and for the ground state both sides of the corollary hold:
$E_{\psi_0} = \varepsilon_0$ and $\psi_0 = 1 \cdot \psi_0$ with
$|1| = 1$. -/
theorem nontrivial_nondegenerate :
    (∀ n, stdHam.energy n = stdHam.energy 0 → n = 0) ∧
      (stdHam.energyExpectation (stdBasis 0) = stdHam.energy 0) ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧ stdBasis 0 = c • stdBasis 0) :=
  ⟨stdNondegenerate, by rw [stdExpectationGround, stdEnergy]; simp,
    ⟨1, norm_one, by simp⟩⟩

end Examples
end Variational
