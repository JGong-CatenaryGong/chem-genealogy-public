/-
  Theory TH-000049 — Variational Theorem (变分定理)
  Spectral expansion lemmas for the variational theorem.

  The reported proof of the variational theorem expands the trial function
  in the complete set of eigenfunctions of $\hat{H}$ and uses
  $E_n \ge E_0$ for all $n$. This module supplies exactly those expansion
  facts in the spectral model of `Definitions.lean`:

  * `summable_coeff_sq` / `tsum_coeff_sq` — Parseval: the squared expansion
    coefficients $|c_n|^2$ are summable with total mass $\|\varphi\|^2$;
  * `energyExpectation_eq` — the decomposition
    $$E_{\varphi} = \|\varphi\|^2 \varepsilon_0
        + \sum_n |c_n|^2 (\varepsilon_n - \varepsilon_0);$$
  * `tsum_eq_zero_iff_forall_eq_zero` — for a summable nonnegative family,
    the total sum vanishes iff every term vanishes.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions

open scoped InnerProductSpace ENNReal

namespace Variational
namespace SpectralHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The squared expansion coefficients $c_n = \langle \psi_n | \varphi\rangle$
form a summable family. -/
theorem summable_coeff_sq (H : SpectralHamiltonian E) (φ : E) :
    Summable fun n => ‖H.coeff φ n‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) hp (H.basis.repr φ)
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  exact h.summable

/-- Parseval for the eigenbasis: $\sum_n |c_n|^2 = \|\varphi\|^2$. -/
theorem tsum_coeff_sq (H : SpectralHamiltonian E) (φ : E) :
    ∑' n, ‖H.coeff φ n‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) hp (H.basis.repr φ)
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  calc ∑' n, ‖H.coeff φ n‖ ^ 2 = ‖H.basis.repr φ‖ ^ 2 := h.symm
    _ = ‖φ‖ ^ 2 := by rw [H.basis.repr.norm_map]

/-- The variational integral decomposed around the ground-state energy:
$$E_{\varphi} = \|\varphi\|^2 \varepsilon_0
    + \sum_n |c_n|^2 (\varepsilon_n - \varepsilon_0).$$
The second sum is a sum of nonnegative terms because
$\varepsilon_n \ge \varepsilon_0$. -/
theorem energyExpectation_eq (H : SpectralHamiltonian E) (φ : E)
    (hwb : H.IsWellBehaved φ) :
    H.energyExpectation φ = ‖φ‖ ^ 2 * H.energy 0
      + ∑' n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) := by
  have hws := H.summable_coeff_sq φ
  have hconst : Summable fun n => ‖H.coeff φ n‖ ^ 2 * H.energy 0 :=
    hws.mul_right (H.energy 0)
  have hg : Summable fun n => ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0) := by
    have := hwb.sub hconst
    simpa only [mul_sub] using this
  have hsplit : ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy n
      = (∑' n, ‖H.coeff φ n‖ ^ 2 * (H.energy n - H.energy 0))
        + ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy 0 := by
    rw [← tsum_add hg hconst]
    exact tsum_congr fun n => by ring
  rw [energyExpectation, hsplit, tsum_mul_right, H.tsum_coeff_sq φ]
  ring

/-- For a summable nonnegative real family, the total sum vanishes if and
only if every term vanishes. -/
theorem tsum_eq_zero_iff_forall_eq_zero {f : ℕ → ℝ} (hf : Summable f)
    (hnonneg : ∀ n, 0 ≤ f n) : (∑' n, f n = 0) ↔ ∀ n, f n = 0 := by
  constructor
  · intro h n
    have hle : f n ≤ ∑' j, f j := le_tsum hf n fun j _ => hnonneg j
    have hzero : f n ≤ 0 := by rw [h] at hle; exact hle
    exact le_antisymm hzero (hnonneg n)
  · intro h
    have hzero : f = fun _ => 0 := funext h
    simp only [hzero, tsum_zero]

end SpectralHamiltonian
end Variational
