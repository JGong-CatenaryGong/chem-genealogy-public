/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), exponential series over an orthonormal family.

  虚时基态投影：正交族上的指数级数.

  Generic lemmas (no `SpectralSystem`): convergence of `∑' i, (c i * e^{-(a i) t}) • v i` for
  square-summable `c` and rates `a i` bounded below, quadratic bounds for `x² e^{-x s}`, the
  second-order remainder of the exponential factors, and differentiability of the series in `t`
  at every `t > 0` (`hasDerivAt_exp_smul`).

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} {v : ι → E}

/-- Elementary remainder bound for the real exponential: `|e^u - 1 - u| ≤ 3 u² e^{|u|}`. -/
theorem abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ 3 * u ^ 2 * Real.exp |u| := by
  rcases le_total |u| 1 with h | h
  · have hle : |Real.exp u - 1 - u| ≤ u ^ 2 := by
      have h' : ‖u‖ ≤ 1 := by simpa using h
      have hle := Real.norm_exp_sub_one_sub_id_le h'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs] at hle
      simpa using hle
    calc |Real.exp u - 1 - u| ≤ u ^ 2 := hle
      _ = u ^ 2 * 1 := (mul_one _).symm
      _ ≤ 3 * u ^ 2 * Real.exp |u| := by
          nlinarith [mul_nonneg (sq_nonneg u)
            (show 0 ≤ 3 * Real.exp |u| - 1 by
              linarith [Real.add_one_le_exp |u|, abs_nonneg u])]
  · calc |Real.exp u - 1 - u| = |Real.exp u - (1 + u)| := by rw [sub_sub]
      _ ≤ |Real.exp u| + |1 + u| := abs_sub _ _
      _ ≤ |Real.exp u| + (|1| + |u|) := by
          have h := abs_add_le (1 : ℝ) u
          linarith
      _ = Real.exp u + 1 + |u| := by rw [abs_of_pos (Real.exp_pos u), abs_one]; ring
      _ ≤ 3 * u ^ 2 * Real.exp |u| := by
          rw [show 3 * u ^ 2 * Real.exp |u| = 3 * (u * u) * Real.exp |u| by ring]
          have h1 : 1 ≤ |u| ^ 2 := by nlinarith [abs_nonneg u]
          have h2 : |u| ≤ |u| ^ 2 := by nlinarith [abs_nonneg u]
          have he : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp_of_le (le_abs_self u)
          have he1 : 1 ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
          rw [sq_abs] at h1 h2
          have k1 : 1 * Real.exp |u| ≤ u ^ 2 * Real.exp |u| :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          rw [one_mul] at k1
          have k2 : 1 ≤ u ^ 2 * Real.exp |u| :=
            h1.trans (le_mul_of_one_le_right (sq_nonneg u) he1)
          have k3 : |u| ≤ u ^ 2 * Real.exp |u| :=
            h2.trans (le_mul_of_one_le_right (sq_nonneg u) he1)
          nlinarith

/-- Squared norm of a scaled exponential coefficient. -/
theorem norm_mul_exp_sq (z : ℂ) (x t : ℝ) :
    ‖z * Complex.exp (-x * t)‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (-(x * (2 * t))) := by
  have h1 : ‖Complex.exp (-x * t)‖ = Real.exp (-x * t) := by
    have h2 : Complex.exp (-x * t) = (Real.exp (-x * t) : ℝ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_mul, h1, mul_pow, ChemLean.ITSP.exp_sq,
    show (2 * (-x * t) : ℝ) = -(x * (2 * t)) by ring]

/-- Squared norm of a scaled exponential coefficient (exponent written as one real number). -/
theorem norm_mul_exp_sq' (z : ℂ) (x t : ℝ) :
    ‖z * Complex.exp ((-x * t : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (-(x * (2 * t))) := by
  rw [show Complex.exp ((-x * t : ℝ) : ℂ) = Complex.exp (-x * t) by
    congr 1; push_cast; rfl, norm_mul_exp_sq]

/-- For `s > 0` and `x ≥ -m`, the rate `x² e^{-x s}` is bounded by `(2/s)² + m² e^{2ms}`. -/

theorem rate_sq_exp_le {x s m : ℝ} (hx : -m ≤ x) (hs : 0 < s) :
    x ^ 2 * Real.exp (-(x * s)) ≤ (2 / s) ^ 2 + m ^ 2 * Real.exp (2 * (m * s)) := by
  rcases le_total 0 x with hx0 | hx0
  · have hkey : x * Real.exp (-(x * (s / 2))) ≤ 2 / s := by
      have h1 : x * (s / 2) + 1 ≤ Real.exp (x * (s / 2)) := Real.add_one_le_exp _
      have h2 : x * (s / 2) * Real.exp (-(x * (s / 2)))
          ≤ Real.exp (x * (s / 2)) * Real.exp (-(x * (s / 2))) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / s by positivity)
      rw [show 2 / s * (x * (s / 2) * Real.exp (-(x * (s / 2))))
          = x * Real.exp (-(x * (s / 2))) by field_simp, mul_one] at h3
      exact h3
    have hsplit : Real.exp (-(x * (s / 2))) * Real.exp (-(x * (s / 2)))
        = Real.exp (-(x * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x ^ 2 * Real.exp (-(x * s))
        = (x * Real.exp (-(x * (s / 2)))) * (x * Real.exp (-(x * (s / 2)))) := by
          rw [pow_two, ← hsplit]; ring
      _ ≤ (2 / s) * (x * Real.exp (-(x * (s / 2)))) :=
          mul_le_mul_of_nonneg_right hkey (mul_nonneg hx0 (Real.exp_pos _).le)
      _ ≤ (2 / s) * (2 / s) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = (2 / s) ^ 2 := by rw [pow_two]
      _ ≤ (2 / s) ^ 2 + m ^ 2 * Real.exp (2 * (m * s)) :=
          le_add_of_nonneg_right (by positivity)
  · have hm : 0 ≤ m := by linarith
    have hx2 : x ^ 2 ≤ m ^ 2 := by
      have hnn : 0 ≤ (m - x) * (m + x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hexp : Real.exp (-(x * s)) ≤ Real.exp (2 * (m * s)) :=
      Real.exp_le_exp_of_le
        (by nlinarith [mul_le_mul_of_nonneg_right (show -x ≤ m by linarith) hs.le])
    calc x ^ 2 * Real.exp (-(x * s)) ≤ m ^ 2 * Real.exp (2 * (m * s)) :=
          mul_le_mul hx2 hexp (Real.exp_pos _).le (sq_nonneg m)
      _ ≤ (2 / s) ^ 2 + m ^ 2 * Real.exp (2 * (m * s)) := le_add_of_nonneg_left (by positivity)

/-- For `s > 0` and `x ≥ -m` (with `m ≥ 0`), the shifted rate `(x + v)² e^{-x s}` is bounded. -/
theorem rate_shift_sq_exp_le {x s m v : ℝ} (hm : 0 ≤ m) (hx : -m ≤ x) (hs : 0 < s) :
    (x + v) ^ 2 * Real.exp (-(x * s))
      ≤ 2 * ((2 / s) ^ 2 + (m ^ 2 + v ^ 2) * Real.exp (2 * (m * s))) := by
  have he : 0 ≤ Real.exp (-(x * s)) := (Real.exp_pos _).le
  have hnn : 0 ≤ (x - v) ^ 2 * Real.exp (-(x * s)) :=
    mul_nonneg (sq_nonneg _) he
  have h1 : (x + v) ^ 2 * Real.exp (-(x * s))
      ≤ 2 * (x ^ 2 * Real.exp (-(x * s))) + 2 * (v ^ 2 * Real.exp (-(x * s))) := by
    nlinarith
  have h2 := rate_sq_exp_le hx hs
  have h3 : Real.exp (-(x * s)) ≤ Real.exp (2 * (m * s)) :=
    Real.exp_le_exp_of_le
      (by nlinarith [mul_le_mul_of_nonneg_right (show -x ≤ m by linarith) hs.le])
  have h4 : v ^ 2 * Real.exp (-(x * s)) ≤ v ^ 2 * Real.exp (2 * (m * s)) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg v)
  calc (x + v) ^ 2 * Real.exp (-(x * s))
      ≤ 2 * (x ^ 2 * Real.exp (-(x * s))) + 2 * (v ^ 2 * Real.exp (-(x * s))) := h1
    _ ≤ 2 * ((2 / s) ^ 2 + m ^ 2 * Real.exp (2 * (m * s)))
        + 2 * (v ^ 2 * Real.exp (2 * (m * s))) := by linarith
    _ = 2 * ((2 / s) ^ 2 + (m ^ 2 + v ^ 2) * Real.exp (2 * (m * s))) := by ring

/-- The second-order remainder of the exponential factor with rate `x` between the times
`t` and `s`: `e^{-x s} - e^{-x t} + (s - t) x e^{-x t}` (the Taylor remainder of order two
when `s = t + r`). -/
def expRemainder (x t s r : ℝ) : ℂ :=
  Complex.exp (-x * s) - Complex.exp (-x * t) + (r : ℂ) * (x * Complex.exp (-x * t))

/-- Second-order remainder bound for the exponential factors, uniform in the rate `x ≥ -m`. -/
theorem norm_expRemainder_le {x t s r m : ℝ} (hm : 0 ≤ m) (hx : -m ≤ x) (ht : 0 < t)
    (hsr : t + r = s) (hr : |r| ≤ t / 2) :
    ‖expRemainder x t s r‖ ≤ 3 * ((2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t))) * r ^ 2 := by
  subst s
  have cast : ∀ y z : ℝ, Complex.exp (-x * (y + z)) = (Real.exp (-x * (y + z)) : ℝ) := by
    intro y z
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have cast1 : Complex.exp (-x * t) = (Real.exp (-x * t) : ℝ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  unfold expRemainder
  push_cast
  rw [cast t r, cast1, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have hR : Real.exp (-x * (t + r)) - Real.exp (-x * t) + r * (x * Real.exp (-x * t))
      = Real.exp (-x * t) * (Real.exp (-x * r) - 1 + x * r) := by
    have e2 : Real.exp (-x * (t + r)) = Real.exp (-x * t) * Real.exp (-x * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2]; ring
  rw [hR, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := abs_exp_sub_one_sub_le (-x * r)
  rw [show Real.exp (-x * r) - 1 - -x * r = Real.exp (-x * r) - 1 + x * r from by ring,
    show (-x * r) ^ 2 = (x * r) ^ 2 from by ring,
    show |-x * r| = |x| * |r| from by rw [abs_mul, abs_neg], mul_pow] at h
  have hrate : x ^ 2 * Real.exp (-x * t) * Real.exp (|x| * |r|)
      ≤ (2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t)) := by
    rcases le_total 0 x with hx0 | hx0
    · have habs : |x| = x := abs_of_nonneg hx0
      have h1 : t / 2 ≤ t - |r| := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hx0
      have hexp : Real.exp (-x * t) * Real.exp (|x| * |r|) ≤ Real.exp (-(x * (t / 2))) := by
        rw [habs, ← Real.exp_add]
        refine Real.exp_le_exp_of_le ?_
        nlinarith
      calc x ^ 2 * Real.exp (-x * t) * Real.exp (|x| * |r|)
          = x ^ 2 * (Real.exp (-x * t) * Real.exp (|x| * |r|)) := by ring
        _ ≤ x ^ 2 * Real.exp (-(x * (t / 2))) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg x)
        _ ≤ (2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * (t / 2))) :=
            rate_sq_exp_le hx (by linarith)
        _ ≤ (2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t)) := by
            have k : m * (t / 2) ≤ m * t := mul_le_mul_of_nonneg_left (by linarith) hm
            have k2 : Real.exp (2 * (m * (t / 2))) ≤ Real.exp (2 * (m * t)) :=
              Real.exp_le_exp_of_le (by nlinarith)
            have k3 : m ^ 2 * Real.exp (2 * (m * (t / 2)))
                ≤ m ^ 2 * Real.exp (2 * (m * t)) :=
              mul_le_mul_of_nonneg_left k2 (sq_nonneg m)
            linarith
    · have hm0 : 0 ≤ m := by linarith
      have habs : |x| = -x := abs_of_nonpos hx0
      have hx2 : x ^ 2 ≤ m ^ 2 := by
        have hnn : 0 ≤ (m - x) * (m + x) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hexp : Real.exp (-x * t) * Real.exp (|x| * |r|) ≤ Real.exp (2 * (m * t)) := by
        rw [habs, ← Real.exp_add]
        refine Real.exp_le_exp_of_le ?_
        have k1 := mul_le_mul_of_nonneg_right (show -x ≤ m by linarith) ht.le
        have k2 := mul_le_mul_of_nonneg_right (show -x ≤ m by linarith) (abs_nonneg r)
        have k3 : m * |r| ≤ m * (t / 2) := mul_le_mul_of_nonneg_left hr hm0
        nlinarith
      calc x ^ 2 * Real.exp (-x * t) * Real.exp (|x| * |r|)
          = x ^ 2 * (Real.exp (-x * t) * Real.exp (|x| * |r|)) := by ring
        _ ≤ m ^ 2 * Real.exp (2 * (m * t)) :=
            mul_le_mul hx2 hexp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (sq_nonneg m)
        _ ≤ (2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t)) :=
            le_add_of_nonneg_left (by positivity)
  calc Real.exp (-x * t) * |Real.exp (-x * r) - 1 + x * r|
      ≤ Real.exp (-x * t) * (3 * (x ^ 2 * r ^ 2) * Real.exp (|x| * |r|)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 3 * (x ^ 2 * Real.exp (-x * t) * Real.exp (|x| * |r|)) * r ^ 2 := by ring
    _ ≤ 3 * ((2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t))) * r ^ 2 := by
        have h3 : 3 * (x ^ 2 * Real.exp (-x * t) * Real.exp (|x| * |r|))
            ≤ 3 * ((2 / (t / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * t))) := by linarith
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg r)

/-- Convergence of the exponential series with square-summable coefficients. -/
theorem summable_exp_smul (hv : Orthonormal ℂ v) {c : ι → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2)
    (a : ι → ℝ) {m : ℝ} (ha : ∀ i, -m ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun i => (c i * Complex.exp (-(a i) * t)) • v i := by
  have hb : ∀ i, ‖c i * Complex.exp (-(a i) * t)‖ ^ 2
      ≤ Real.exp (2 * (m * t)) * ‖c i‖ ^ 2 := by
    intro i
    rw [norm_mul_exp_sq, mul_comm (Real.exp (2 * (m * t)))]
    have hexp : Real.exp (-(a i * (2 * t))) ≤ Real.exp (2 * (m * t)) := by
      refine Real.exp_le_exp_of_le ?_
      nlinarith [mul_le_mul_of_nonneg_right (ha i) ht]
    exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  exact summable_smul_of_orthonormal_sq_summable hv
    (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb (Summable.mul_left _ hc))

/-- Convergence of the termwise derivative series. -/
theorem summable_rate_exp_smul (hv : Orthonormal ℂ v) {c : ι → ℂ}
    (hc : Summable fun i => ‖c i‖ ^ 2) (a : ι → ℝ) {m : ℝ} (ha : ∀ i, -m ≤ a i) {τ : ℝ}
    (hτ : 0 < τ) :
    Summable fun i => (-(a i) * (c i * Complex.exp (-(a i) * τ))) • v i := by
  have hb : ∀ i, ‖-(a i) * (c i * Complex.exp (-(a i) * τ))‖ ^ 2
      ≤ ((2 / (2 * τ)) ^ 2 + m ^ 2 * Real.exp (2 * (m * (2 * τ)))) * ‖c i‖ ^ 2 := by
    intro i
    rw [Complex.norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_mul_exp_sq]
    have hle := rate_sq_exp_le (ha i) (show 0 < 2 * τ by positivity)
    have h1 : ‖c i‖ ^ 2 * (a i ^ 2 * Real.exp (-(a i * (2 * τ))))
        ≤ ‖c i‖ ^ 2 * ((2 / (2 * τ)) ^ 2 + m ^ 2 * Real.exp (2 * (m * (2 * τ)))) :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    convert h1 using 1 <;> ring
  exact summable_smul_of_orthonormal_sq_summable hv
    (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb (Summable.mul_left _ hc))

/-- The remainder of the exponential series is the series of the termwise remainders. -/
theorem exp_smul_tsum_sub_eq (hv : Orthonormal ℂ v) {c : ι → ℂ}
    (hc : Summable fun i => ‖c i‖ ^ 2) (a : ι → ℝ) {m : ℝ} (ha : ∀ i, -m ≤ a i)
    {t s r : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    (∑' i, (c i * Complex.exp (-(a i) * s)) • v i)
        - (∑' i, (c i * Complex.exp (-(a i) * t)) • v i)
        - r • (∑' i, (-(a i) * (c i * Complex.exp (-(a i) * t))) • v i)
        = ∑' i, (c i * expRemainder (a i) t s r) • v i := by
  have h1 := (summable_exp_smul hv hc a ha hs).hasSum
  have h2 := (summable_exp_smul hv hc a ha ht.le).hasSum
  have h3 := (summable_rate_exp_smul hv hc a ha ht).hasSum
  rw [← ((h1.sub h2).sub (h3.const_smul r)).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [← smul_assoc, Complex.real_smul, ← sub_smul, ← sub_smul]
  congr 1
  unfold expRemainder
  ring

/-- The exponential series `t ↦ ∑' i, (c i * e^{-(a i) t}) • v i` over an orthonormal family is
differentiable at every `t > 0`, provided the rates `a i` are bounded below. -/
theorem hasDerivAt_exp_smul (hv : Orthonormal ℂ v) {c : ι → ℂ}
    (hc : Summable fun i => ‖c i‖ ^ 2) (a : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) (ha : ∀ i, -m ≤ a i)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (𝕜 := ℝ) (fun t => ∑' i, (c i * Complex.exp (-(a i) * t)) • v i)
      (∑' i, (-(a i) * (c i * Complex.exp (-(a i) * τ))) • v i) τ := by
  have hK0 : 0 ≤ 3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ))) := by positivity
  have main : Tendsto (fun r : ℝ => ‖r‖⁻¹ *
      ‖(∑' i, (c i * Complex.exp (-(a i) * (τ + r))) • v i)
        - (∑' i, (c i * Complex.exp (-(a i) * τ)) • v i)
        - r • (∑' i, (-(a i) * (c i * Complex.exp (-(a i) * τ))) • v i)‖)
      (𝓝 0) (𝓝 0) := by
    have hbound : Tendsto (fun r : ℝ =>
        Real.sqrt (∑' i, ‖c i‖ ^ 2)
          * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |r|)
        (𝓝 0) (𝓝 0) := by
      have h1 : Continuous (fun r : ℝ => Real.sqrt (∑' i, ‖c i‖ ^ 2)
          * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |r|) := by
        fun_prop
      have h2 : Tendsto (fun r : ℝ => Real.sqrt (∑' i, ‖c i‖ ^ 2)
          * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |r|)
          (𝓝 0) (𝓝 (Real.sqrt (∑' i, ‖c i‖ ^ 2)
          * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |0|)) :=
        h1.continuousAt.tendsto
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun r => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
    filter_upwards [Icc_mem_nhds (show -τ / 2 < 0 by linarith) (show 0 < τ / 2 by linarith)] with r hr
    have hrr : |r| ≤ τ / 2 := abs_le.mpr ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    have htr : 0 ≤ τ + r := by
      obtain ⟨h1, h2⟩ := hr
      linarith
    rw [← Complex.ofReal_add]
    generalize hsr : τ + r = s
    have hs0 : 0 ≤ s := by
      rw [← hsr]
      exact htr
    rw [exp_smul_tsum_sub_eq hv hc a ha hτ hs0]
    have hsq : ∀ i, ‖c i * expRemainder (a i) τ s r‖ ^ 2
        ≤ ‖c i‖ ^ 2 * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ))) * r ^ 2) ^ 2 := by
      intro i
      rw [Complex.norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK0 (sq_nonneg r))).mpr
          (norm_expRemainder_le hm (ha i) hτ hsr hrr)) (sq_nonneg _)
    have hsumR : Summable fun i => (c i * expRemainder (a i) τ s r) • v i :=
      summable_smul_of_orthonormal_sq_summable hv
        (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hsq (Summable.mul_right _ hc))
    calc ‖r‖⁻¹ * ‖∑' i, (c i * expRemainder (a i) τ s r) • v i‖
        ≤ ‖r‖⁻¹ * Real.sqrt ((∑' i, ‖c i‖ ^ 2)
            * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ))) * r ^ 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
          rw [← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          refine le_trans (norm_tsum_smul_sq_le hv hsumR (Summable.mul_right _ hc) hsq) ?_
          rw [tsum_mul_right]
    _ ≤ Real.sqrt (∑' i, ‖c i‖ ^ 2)
        * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |r| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.norm_eq_abs]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [show r ^ 2 = |r| * |r| by rw [← sq_abs, pow_two]]
          have hid : |r|⁻¹ * |r| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hr0)
          rw [show |r|⁻¹ * (Real.sqrt (∑' i, ‖c i‖ ^ 2)
                * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ))) * (|r| * |r|)))
              = (Real.sqrt (∑' i, ‖c i‖ ^ 2)
                  * (3 * ((2 / (τ / 2)) ^ 2 + m ^ 2 * Real.exp (2 * (m * τ)))) * |r|)
                  * (|r|⁻¹ * |r|) by ring, hid, mul_one]
  rw [hasDerivAt_iff_tendsto]
  have hsub : Tendsto (fun x' : ℝ => x' - τ) (𝓝 τ) (𝓝 0) := by
    have h1 : Continuous (fun x' : ℝ => x' - τ) := by fun_prop
    have h2 : Tendsto (fun x' : ℝ => x' - τ) (𝓝 τ) (𝓝 (τ - τ)) := h1.continuousAt.tendsto
    simpa using h2
  refine (main.comp hsub).congr' (Eventually.of_forall fun x' => ?_)
  simp only [Function.comp_apply]
  have hcast : (((τ + (x' - τ) : ℝ) : ℂ)) = (τ : ℂ) + ((x' - τ : ℝ) : ℂ) := Complex.ofReal_add _ _
  rw [← hcast, show (τ + (x' - τ) : ℝ) = x' from by ring]

/-- Version of `hasDerivAt_exp_smul` with each exponent written as a single real number. -/
theorem hasDerivAt_exp_smul' (hv : Orthonormal ℂ v) {c : ι → ℂ}
    (hc : Summable fun i => ‖c i‖ ^ 2) (a : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) (ha : ∀ i, -m ≤ a i)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (𝕜 := ℝ) (fun t => ∑' i, (c i * Complex.exp ((-a i * t : ℝ) : ℂ)) • v i)
      (∑' i, (-(a i) * (c i * Complex.exp ((-a i * τ : ℝ) : ℂ))) • v i) τ := by
  have hcast : ∀ (t : ℝ) (i : ι),
      ((-a i * t : ℝ) : ℂ) = ((-a i : ℝ) : ℂ) * ((t : ℝ) : ℂ) := by
    intro t i
    push_cast
    rfl
  simp only [hcast]
  exact hasDerivAt_exp_smul hv hc a hm ha hτ

end

end ChemLean.ITSP
