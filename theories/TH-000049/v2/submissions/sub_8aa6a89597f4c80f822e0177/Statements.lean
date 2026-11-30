/-
  Theory TH-000049 — Variational Theorem (变分定理)
  Statements module: the reported statement and its equality clause.

  Reported statement (statement_en):
  For any normalized, well-behaved trial function $\varphi$ satisfying the
  boundary conditions of the problem, the variational integral
  $$E_{\varphi} = \langle \varphi | \hat{H} | \varphi \rangle
      = \int \varphi^{*} \hat{H} \varphi \, d\tau$$
  obeys $E_{\varphi} \ge E_{0}$, where $E_{0}$ is the true ground-state
  energy; equality holds if and only if $\varphi$ is the exact ground-state
  eigenfunction. The proof expands $\varphi$ in the complete set of
  eigenfunctions of $\hat{H}$ and uses $E_n \ge E_0$ for all $n$.

  Formal counterpart (spectral model, see `Definitions.lean`):
  * normalized: $\|\varphi\| = 1$;
  * well-behaved / boundary conditions: $E_{\varphi}$ converges, i.e.
    $\varphi$ lies in the form domain (`SpectralHamiltonian.IsWellBehaved`);
  * variational integral: $E_{\varphi}
      = \sum_n |c_n|^2 \varepsilon_n$ with
    $c_n = \langle \psi_n | \varphi \rangle$;
  * ground-state energy: $\varepsilon_0$, with
    $\varepsilon_0 \le \varepsilon_n$ for all $n$;
  * ground-state eigenfunction: no excited-state components
    (`SpectralHamiltonian.IsGroundStateEigenfunction`). In the
    non-degenerate case this is exactly $\varphi = c\,\psi_0$ with
    $|c| = 1$, the "exact ground-state eigenfunction" up to an irrelevant
    phase; this is stated separately below.

  No hypothesis of the reported statement is strengthened, weakened or
  dropped: the quantification is over all normalized, well-behaved trial
  states $\varphi$. The theorems are conditional on the explicit spectral
  model `H : SpectralHamiltonian E` and on the explicit hypotheses `hφ` and
  `hwb`; this conditionality is recorded in report.json (`premise_gaps`).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Proofs.Spectral

open scoped InnerProductSpace ENNReal

namespace Variational
namespace SpectralHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Main statement: the variational upper bound -/

/-- **Variational theorem (upper bound).** The variational integral of any
normalized, well-behaved trial state is an upper bound for the exact
ground-state energy:
$$E_{0} \le E_{\varphi} = \sum_n |c_n|^2 \varepsilon_n.$$ -/
theorem variational_upper_bound (H : SpectralHamiltonian E) (φ : E)
    (hφ : ‖φ‖ = 1) (hwb : H.IsWellBehaved φ) :
    H.energy 0 ≤ H.energyExpectation φ := by
  have hws := H.summable_coeff_sq φ
  have hconst : Summable fun n => ‖H.coeff φ n‖ ^ 2 * H.energy 0 :=
    hws.mul_right (H.energy 0)
  have hle : ∀ n, ‖H.coeff φ n‖ ^ 2 * H.energy 0
      ≤ ‖H.coeff φ n‖ ^ 2 * H.energy n :=
    fun n => mul_le_mul_of_nonneg_left (H.ground_le n) (sq_nonneg _)
  have hineq : ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy 0
      ≤ ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy n :=
    tsum_le_tsum hle hconst hwb
  have hL : ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy 0 = H.energy 0 := by
    rw [tsum_mul_right, H.tsum_coeff_sq φ, hφ, one_pow, one_mul]
  rw [hL] at hineq
  exact hineq

/-! ### Equality clause -/

/-- **Equality clause of the variational theorem.** Equality
$E_{\varphi} = E_{0}$ holds if and only if the trial state has no
excited-state components, i.e. $\varphi$ is a ground-state eigenfunction of
$\hat{H}$ (an eigenvector with eigenvalue $\varepsilon_0$). -/
theorem variational_eq_iff (H : SpectralHamiltonian E) (φ : E)
    (hφ : ‖φ‖ = 1) (hwb : H.IsWellBehaved φ) :
    H.energyExpectation φ = H.energy 0 ↔ H.IsGroundStateEigenfunction φ := by
  have hws := H.summable_coeff_sq φ
  have hg : Summable fun n => ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) := by
    have hconst : Summable fun n => ‖H.coeff φ n‖ ^ 2 * H.energy 0 :=
      hws.mul_right (H.energy 0)
    have := hwb.sub hconst
    simpa only [mul_sub] using this
  have hg0 : ∀ n, 0 ≤ ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) := fun n =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (H.ground_le n))
  have hdecomp : H.energyExpectation φ
      = H.energy 0 + ∑' n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) := by
    rw [H.energyExpectation_eq φ hwb, hφ]
    simp only [one_pow, one_mul]
  rw [hdecomp]
  constructor
  · intro h
    have hS : ∑' n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) = 0 := by
      linarith
    have hall := (tsum_eq_zero_iff_forall_eq_zero hg hg0).mp hS
    intro n hn
    rcases mul_eq_zero.mp (hall n) with hw | hε
    · have hnorm : ‖H.coeff φ n‖ = 0 := sq_eq_zero_iff.mp hw
      exact norm_eq_zero.mp hnorm
    · exact absurd (sub_eq_zero.mp hε) hn
  · intro hgs
    have hall : ∀ n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) = 0 := by
      intro n
      by_cases hn : H.energy n = H.energy 0
      · rw [hn, sub_self, mul_zero]
      · have hc : H.coeff φ n = 0 := hgs n hn
        rw [hc]
        simp
    have hS : ∑' n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) = 0 :=
      (tsum_eq_zero_iff_forall_eq_zero hg hg0).mpr hall
    rw [hS, add_zero]

/-- **Equality clause, non-degenerate case.** If the ground-state energy is
non-degenerate ($\varepsilon_n = \varepsilon_0$ forces $n = 0$), equality
holds if and only if the trial state *is* the exact ground-state
eigenfunction, up to an irrelevant phase:
$\varphi = c\,\psi_0$ with $|c| = 1$. -/
theorem variational_eq_iff_nondegenerate (H : SpectralHamiltonian E) (φ : E)
    (hnd : ∀ n, H.energy n = H.energy 0 → n = 0)
    (hφ : ‖φ‖ = 1) (hwb : H.IsWellBehaved φ) :
    H.energyExpectation φ = H.energy 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • H.basis 0 := by
  rw [H.variational_eq_iff φ hφ hwb]
  constructor
  · intro hgs
    have hc : ∀ n, n ≠ 0 → H.basis.repr φ n = 0 := by
      intro n hn
      exact hgs n fun hε => hn (hnd n hε)
    have htsum : ∑' n, H.basis.repr φ n • H.basis n = φ :=
      (H.basis.hasSum_repr φ).tsum_eq
    have hsingle : ∑' n, H.basis.repr φ n • H.basis n
        = H.basis.repr φ 0 • H.basis 0 :=
      tsum_eq_single 0 fun n hn => by rw [hc n hn, zero_smul]
    have hφeq : φ = H.basis.repr φ 0 • H.basis 0 := htsum.symm.trans hsingle
    have hb : ‖H.basis 0‖ = 1 := H.basis.orthonormal.1 0
    have hc_norm : ‖H.basis.repr φ 0‖ = 1 := by
      have h := hφ
      rw [hφeq, norm_smul, hb, mul_one] at h
      exact h
    exact ⟨H.basis.repr φ 0, hc_norm, hφeq⟩
  · rintro ⟨c, _hc, rfl⟩
    intro n hn
    have hn0 : n ≠ 0 := fun h => hn (by rw [h])
    rw [coeff, HilbertBasis.repr_apply_apply, inner_smul_right,
      H.basis.orthonormal.2 hn0, mul_zero]

end SpectralHamiltonian
end Variational
