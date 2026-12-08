/-
  Rouse Normal Modes — relaxation law and center of mass.
  Rouse 简正模 — 松弛律与质心。

  Proves the `p = 0` center-of-mass identity and the uniqueness of the scalar
  free-draining relaxation ODE, yielding the exponential ensemble
  autocorrelation `⟨X_p(t)·X_p(0)⟩ = ⟨X_p²⟩ e^{-t/τ_p}`.
  证明 `p = 0` 质心恒等式以及标量自由排水松弛 ODE 的唯一性，从而得到
  指数系综自相关 `⟨X_p(t)·X_p(0)⟩ = ⟨X_p²⟩ e^{-t/τ_p}`。
-/
import Definitions

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

/-! ### Center-of-mass mode / 质心模 -/

lemma sqrt_two_div_eq (N : ℕ) (hN : 0 < N) :
    Real.sqrt (2 / (N : ℝ)) = Real.sqrt (2 * (N : ℝ)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : (Real.sqrt (2 / (N : ℝ))) ^ 2 = (Real.sqrt (2 * (N : ℝ)) / (N : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have h1 : 0 ≤ Real.sqrt (2 / (N : ℝ)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (2 * (N : ℝ)) / (N : ℝ) := by positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hpos : 0 < Real.sqrt (2 / (N : ℝ)) := by
      apply Real.sqrt_pos.mpr
      positivity
    linarith

theorem rouseMode_zero_centerOfMass (N : ℕ) (hN : 0 < N) (R : ℕ → ℝ) :
    rouseMode N R 0 = Real.sqrt (2 * (N : ℝ)) * centerOfMass N R := by
  unfold rouseMode centerOfMass
  have hk : ∀ j : ℕ, cosKernel N 0 j = 1 := by
    intro j
    unfold cosKernel
    simp
  simp only [hk, mul_one]
  rw [sqrt_two_div_eq N hN]
  ring

lemma eigenvalue_zero (N : ℕ) : rouseEigenvalue N 0 = 0 := by
  unfold rouseEigenvalue
  simp

/-! ### Linear relaxation and ensemble autocorrelation
    线性松弛与系综自相关 -/

theorem linear_relaxation_unique {τ x₀ : ℝ} (hτ : τ ≠ 0) {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-(1 / τ) * x t) t) (h0 : x 0 = x₀) :
    ∀ t, x t = x₀ * Real.exp (-t / τ) := by
  have hderiv : ∀ t, HasDerivAt (fun s : ℝ => x s * Real.exp (s / τ)) 0 t := by
    intro t
    have h1 : HasDerivAt x (-(1 / τ) * x t) t := hx t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / τ))
        (Real.exp (t / τ) * (1 / τ)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (t / τ)).comp t ((hasDerivAt_id t).div_const τ)
    have hm := h1.mul h2
    convert hm using 1
    ring
  have hdiff : Differentiable ℝ (fun s : ℝ => x s * Real.exp (s / τ)) :=
    fun t => (hderiv t).differentiableAt
  have hconst : ∀ t : ℝ, x t * Real.exp (t / τ) = x 0 := by
    intro t
    have h := is_const_of_deriv_eq_zero hdiff (fun t => (hderiv t).deriv) t 0
    simpa using h
  intro t
  have ht := hconst t
  rw [h0] at ht
  have he : Real.exp (t / τ) ≠ 0 := Real.exp_ne_zero _
  calc x t = (x t * Real.exp (t / τ)) / Real.exp (t / τ) := by field_simp
    _ = x₀ / Real.exp (t / τ) := by rw [ht]
    _ = x₀ * Real.exp (-t / τ) := by
      rw [show -t / τ = -(t / τ) by ring, Real.exp_neg, div_eq_mul_inv]

theorem mode_autocorrelation_exponential {Ω : Type*} (E : EnsembleAverage Ω)
    {τ : ℝ} (hτ : τ ≠ 0) (X : Ω → ℝ) (Xt : ℝ → Ω → ℝ)
    (hode : ∀ ω t, HasDerivAt (fun s : ℝ => Xt s ω) (-(1 / τ) * Xt t ω) t)
    (h0 : ∀ ω, Xt 0 ω = X ω) (t : ℝ) :
    E.avg (fun ω => Xt t ω * X ω) =
      E.avg (fun ω => X ω * X ω) * Real.exp (-t / τ) := by
  have hpoint : ∀ ω, Xt t ω = X ω * Real.exp (-t / τ) := by
    intro ω
    exact linear_relaxation_unique hτ (hode ω) (h0 ω) t
  have hfun : (fun ω => Xt t ω * X ω) =
      fun ω => Real.exp (-t / τ) * (X ω * X ω) := by
    funext ω
    rw [hpoint ω]
    ring
  rw [hfun, E.avg_smul]
  ring

end
end Rouse
