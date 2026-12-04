import Definitions

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs.Moments — the two improper-integral moments / 两个反常积分矩。

  【中文】本模块证明卡片中「直接积分」部分：
  * `integral_exp_neg_div_Ioi` — $\int_0^\infty e^{-t/\tau}\,dt=\tau$（$\tau>0$）；
  * `integral_mul_exp_neg_div_Ioi` — $\int_0^\infty t\,e^{-t/\tau}\,dt=\tau^2$（$\tau>0$）；
  * 相应的可积性引理 `integrableOn_exp_neg_div_Ioi` / `integrableOn_mul_exp_neg_div_Ioi`；
  * `MultiexponentialDecay.integral_intensity` — $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$；
  * `MultiexponentialDecay.integral_mul_intensity` — $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$；
  * `MultiexponentialDecay.tauI_eq_closed_form` —
    $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$。

  [English] This module proves the "direct integration" part of the card:
  * `integral_exp_neg_div_Ioi` — $\int_0^\infty e^{-t/\tau}\,dt=\tau$ for $\tau>0$;
  * `integral_mul_exp_neg_div_Ioi` — $\int_0^\infty t\,e^{-t/\tau}\,dt=\tau^2$ for $\tau>0$;
  * the matching integrability lemmas `integrableOn_exp_neg_div_Ioi` /
    `integrableOn_mul_exp_neg_div_Ioi`;
  * `MultiexponentialDecay.integral_intensity` —
    $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$;
  * `MultiexponentialDecay.integral_mul_intensity` —
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$;
  * `MultiexponentialDecay.tauI_eq_closed_form` —
    $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$.

  两个单组分积分由 Mathlib 的 Gamma 函数反常积分公式
  `Real.integral_rpow_mul_exp_neg_mul_Ioi`（$\int_0^\infty t^{a-1}e^{-rt}dt=(1/r)^a\Gamma(a)$，
  $a=1$ 与 $a=2$）给出；有限求和与积分交换使用 `MeasureTheory.integral_finsetSum`。
  Both single-component integrals come from the Mathlib Gamma-function improper integral
  `Real.integral_rpow_mul_exp_neg_mul_Ioi`
  ($\int_0^\infty t^{a-1}e^{-rt}dt=(1/r)^a\Gamma(a)$ at $a=1$ and $a=2$); the interchange of the
  finite sum with the integral uses `MeasureTheory.integral_finsetSum`.
-/

namespace FLTMOM

open Real MeasureTheory Set

/-- `∫₀^∞ exp (-(r * t)) dt = 1 / r` for `r > 0`.
    / 当 $r>0$ 时 $\int_0^\infty e^{-rt}\,dt=1/r$。 -/
theorem integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, Real.exp (-(r * t)) = 1 / r := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := r) zero_lt_one hr
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  exact h

/-- `∫₀^∞ t * exp (-(r * t)) dt = 1 / r ^ 2` for `r > 0`.
    / 当 $r>0$ 时 $\int_0^\infty t\,e^{-rt}\,dt=1/r^2$。 -/
theorem integral_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, t * Real.exp (-(r * t)) = (1 / r) ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have hfun : (fun t : ℝ => t ^ ((2 : ℝ) - 1) * Real.exp (-(r * t))) =
      fun t => t * Real.exp (-(r * t)) := by
    ext t
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.rpow_one]
  rw [hfun] at h
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hG, mul_one, Real.rpow_two] at h
  exact h

/-- `exp (-(r * t))` is integrable on `(0, ∞)` for `r > 0`.
    / 当 $r>0$ 时 $e^{-rt}$ 在 $(0,\infty)$ 上可积。 -/
theorem integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_mul_Ioi hr]
  positivity

/-- `t * exp (-(r * t))` is integrable on `(0, ∞)` for `r > 0`.
    / 当 $r>0$ 时 $t\,e^{-rt}$ 在 $(0,\infty)$ 上可积。 -/
theorem integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(r * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_mul_exp_neg_mul_Ioi hr]
  positivity

/-- `∫₀^∞ exp (-t / τ) dt = τ` for `τ > 0`.
    / 当 $\tau>0$ 时 $\int_0^\infty e^{-t/\tau}\,dt=\tau$。 -/
theorem integral_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ in Ioi 0, Real.exp (-(t / τ)) = τ := by
  have h : (fun t : ℝ => Real.exp (-(t / τ))) = fun t => Real.exp (-((1 / τ) * t)) := by
    ext t; congr 1; ring
  rw [h, integral_exp_neg_mul_Ioi (one_div_pos.mpr hτ)]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp

/-- `∫₀^∞ t * exp (-t / τ) dt = τ ^ 2` for `τ > 0`.
    / 当 $\tau>0$ 时 $\int_0^\infty t\,e^{-t/\tau}\,dt=\tau^2$。 -/
theorem integral_mul_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ in Ioi 0, t * Real.exp (-(t / τ)) = τ ^ 2 := by
  have h : (fun t : ℝ => t * Real.exp (-(t / τ))) = fun t => t * Real.exp (-((1 / τ) * t)) := by
    ext t; congr 2; ring
  rw [h, integral_mul_exp_neg_mul_Ioi (one_div_pos.mpr hτ)]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp

/-- `exp (-t / τ)` is integrable on `(0, ∞)` for `τ > 0`.
    / 当 $\tau>0$ 时 $e^{-t/\tau}$ 在 $(0,\infty)$ 上可积。 -/
theorem integrableOn_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t / τ))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_div_Ioi hτ]
  exact ne_of_gt hτ

/-- `t * exp (-t / τ)` is integrable on `(0, ∞)` for `τ > 0`.
    / 当 $\tau>0$ 时 $t\,e^{-t/\tau}$ 在 $(0,\infty)$ 上可积。 -/
theorem integrableOn_mul_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(t / τ))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_mul_exp_neg_div_Ioi hτ]
  positivity

namespace MultiexponentialDecay

variable {n : ℕ}

/-- The zeroth moment of the decay: `∫₀^∞ I(t) dt = ∑ i, a i * τ i`.
    / 衰减的零阶矩：$\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$。 -/
theorem integral_intensity (M : MultiexponentialDecay n) :
    ∫ t : ℝ in Ioi 0, M.intensity t = ∑ i, M.a i * M.τ i := by
  unfold intensity
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi (M.hτ _)]
  · intro i _
    exact (integrableOn_exp_neg_div_Ioi (M.hτ i)).const_mul (M.a i)

/-- The first moment of the decay: `∫₀^∞ t I(t) dt = ∑ i, a i * τ i ^ 2`.
    / 衰减的一阶矩：$\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$。 -/
theorem integral_mul_intensity (M : MultiexponentialDecay n) :
    ∫ t : ℝ in Ioi 0, t * M.intensity t = ∑ i, M.a i * (M.τ i) ^ 2 := by
  have hfun : (fun t : ℝ => t * M.intensity t) =
      fun t => ∑ i, M.a i * (t * Real.exp (-(t / M.τ i))) := by
    ext t
    unfold intensity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, integral_mul_exp_neg_div_Ioi (M.hτ _)]
  · intro i _
    exact (integrableOn_mul_exp_neg_div_Ioi (M.hτ i)).const_mul (M.a i)

/-- The integral definition of `τ_I` reduces to the closed form
    `τ_I = ∑ i, a i * τ i ^ 2 / ∑ j, a j * τ j`.
    / `τ_I` 的积分定义化为闭式 $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$。 -/
theorem tauI_eq_closed_form (M : MultiexponentialDecay n) :
    M.tauI = M.secondMoment / M.firstMoment := by
  unfold tauI
  rw [integral_mul_intensity, integral_intensity]
  rfl

end MultiexponentialDecay

end FLTMOM
