/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Proofs module.

  Technical ingredients:

  * evaluation of the normalizing integral `∫₀^∞ exp(-t/τ) dt = τ`;
  * evaluation of the complex Fourier–Laplace integral
    `∫₀^∞ exp((-1/τ + iω)t) dt = -1/(-1/τ + iω)`;
  * extraction of its real and imaginary parts as the two phasor moments;
  * algebra of the universal semicircle;
  * convexity of the closed disk, which turns nonnegative mixtures into disk
    members.

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，证明模块。

  技术要素：

  * 归一化积分 `∫₀^∞ exp(-t/τ) dt = τ`；
  * 复 Fourier–Laplace 积分
    `∫₀^∞ exp((-1/τ + iω)t) dt = -1/(-1/τ + iω)`；
  * 取实部与虚部得到两个相量矩；
  * 普适半圆的代数恒等式；
  * 闭圆盘的凸性，从而非负混合仍落在圆盘内。
-/
import Definitions

open Real Set Filter MeasureTheory
open scoped Topology

namespace PHASOR

lemma alpha_re (τ ω : ℝ) (_hτ : 0 < τ) : (alpha τ ω).re = -1 / τ := by
  unfold alpha
  simp

lemma alpha_re_neg (τ ω : ℝ) (hτ : 0 < τ) : (alpha τ ω).re < 0 := by
  rw [alpha_re τ ω hτ]
  simpa [neg_div] using neg_lt_zero.mpr (one_div_pos.mpr hτ)

lemma alpha_ne_zero (τ ω : ℝ) (hτ : 0 < τ) : alpha τ ω ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [alpha_re τ ω hτ] at hre
  simp at hre
  linarith

lemma decay_integral (I0 τ : ℝ) (hτ : 0 < τ) : normInt I0 τ = I0 * τ := by
  unfold normInt decay
  rw [integral_const_mul]
  have h : (∫ t : ℝ in Ioi 0, Real.exp (-t / τ)) = τ := by
    have h1 : (fun t : ℝ => Real.exp (-t / τ)) =
        (fun t : ℝ => Real.exp ((-(1 / τ)) * t)) := by
      funext t
      congr 1
      field_simp
    rw [h1]
    simpa [neg_div] using
      integral_exp_mul_Ioi (a := -(1 / τ)) (neg_lt_zero.mpr (one_div_pos.mpr hτ)) 0
  rw [h]

lemma cf_integrable (I0 τ ω : ℝ) (hτ : 0 < τ) : IntegrableOn (cf I0 τ ω) (Ioi 0) := by
  unfold cf
  exact (integrableOn_exp_mul_complex_Ioi (a := alpha τ ω) (alpha_re_neg τ ω hτ) 0).const_mul
    (I0 : ℂ)

lemma cosInt_eq_re (I0 τ ω : ℝ) (hτ : 0 < τ) :
    cosInt I0 τ ω = (∫ t : ℝ in Ioi 0, cf I0 τ ω t).re := by
  unfold cosInt decay
  rw [← RCLike.re_eq_complex_re, ← integral_re (cf_integrable I0 τ ω hτ)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  change I0 * Real.exp (-t / τ) * Real.cos (ω * t) = (cf I0 τ ω t).re
  unfold cf
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  have hre : ((alpha τ ω * (t : ℂ)).re) = -t / τ := by
    unfold alpha
    simp
    field_simp
  have him : ((alpha τ ω * (t : ℂ)).im) = ω * t := by
    unfold alpha
    simp
  rw [hre, him]
  ring

lemma sinInt_eq_im (I0 τ ω : ℝ) (hτ : 0 < τ) :
    sinInt I0 τ ω = (∫ t : ℝ in Ioi 0, cf I0 τ ω t).im := by
  unfold sinInt decay
  rw [← RCLike.im_eq_complex_im, ← integral_im (cf_integrable I0 τ ω hτ)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  change I0 * Real.exp (-t / τ) * Real.sin (ω * t) = (cf I0 τ ω t).im
  unfold cf
  rw [Complex.im_ofReal_mul, Complex.exp_im]
  have hre : ((alpha τ ω * (t : ℂ)).re) = -t / τ := by
    unfold alpha
    simp
    field_simp
  have him : ((alpha τ ω * (t : ℂ)).im) = ω * t := by
    unfold alpha
    simp
  rw [hre, him]
  ring

lemma complexMoment_eq (I0 τ ω : ℝ) (hτ : 0 < τ) :
    (∫ t : ℝ in Ioi 0, cf I0 τ ω t) = (I0 : ℂ) * (-1 / alpha τ ω) := by
  unfold cf
  rw [integral_const_mul]
  congr 1
  simpa [alpha] using
    integral_exp_mul_complex_Ioi (a := alpha τ ω) (alpha_re_neg τ ω hτ) 0

lemma invalpha_re (τ ω : ℝ) (hτ : 0 < τ) :
    ((-1 / alpha τ ω)).re = τ / (1 + (ω * τ) ^ 2) := by
  unfold alpha
  rw [← RCLike.re_eq_complex_re, RCLike.div_re]
  rw [RCLike.normSq_apply]
  simp
  field_simp [hτ.ne']

lemma invalpha_im (τ ω : ℝ) (hτ : 0 < τ) :
    ((-1 / alpha τ ω)).im = τ * (ω * τ) / (1 + (ω * τ) ^ 2) := by
  unfold alpha
  rw [← RCLike.im_eq_complex_im, RCLike.div_im]
  rw [RCLike.normSq_apply]
  simp
  field_simp [hτ.ne']

lemma cosInt_formula (I0 τ ω : ℝ) (hτ : 0 < τ) :
    cosInt I0 τ ω = I0 * τ / (1 + (ω * τ) ^ 2) := by
  rw [cosInt_eq_re I0 τ ω hτ, complexMoment_eq I0 τ ω hτ]
  simp [invalpha_re τ ω hτ]
  ring

lemma sinInt_formula (I0 τ ω : ℝ) (hτ : 0 < τ) :
    sinInt I0 τ ω = I0 * τ * (ω * τ) / (1 + (ω * τ) ^ 2) := by
  rw [sinInt_eq_im I0 τ ω hτ, complexMoment_eq I0 τ ω hτ]
  simp [invalpha_im τ ω hτ]
  ring

lemma singleG_pos (τ ω : ℝ) : 0 < singleG τ ω := by
  unfold singleG
  exact one_div_pos.mpr (by positivity)

lemma singleG_le_one (τ ω : ℝ) : singleG τ ω ≤ 1 := by
  unfold singleG
  have hD : 0 < 1 + (ω * τ) ^ 2 := by positivity
  rw [div_le_one hD]
  nlinarith [sq_nonneg (ω * τ)]

lemma singleS_nonneg (τ ω : ℝ) (hτ : 0 < τ) (hω : 0 ≤ ω) : 0 ≤ singleS τ ω := by
  unfold singleS
  exact div_nonneg (mul_nonneg hω hτ.le) (by positivity)

lemma singlePhasor_semicircle (τ ω : ℝ) (hτ : 0 < τ) (hω : 0 ≤ ω) :
    (singleG τ ω - 1 / 2) ^ 2 + (singleS τ ω) ^ 2 = 1 / 4 ∧
      0 < singleG τ ω ∧ singleG τ ω ≤ 1 ∧ 0 ≤ singleS τ ω := by
  refine ⟨?_, singleG_pos τ ω, singleG_le_one τ ω, singleS_nonneg τ ω hτ hω⟩
  unfold singleG singleS
  have hD : 1 + (ω * τ) ^ 2 ≠ 0 := by positivity
  field_simp [hD]
  ring

lemma mkPhasor_mem_disk {g s : ℝ} (h : (g - 1 / 2) ^ 2 + s ^ 2 ≤ 1 / 4) :
    mkPhasor g s ∈ phasorDisk := by
  unfold phasorDisk
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖mkPhasor g s - semicircleCenter‖ ^ 2 = (g - 1 / 2) ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, mkPhasor, semicircleCenter, sub_eq_add_neg]
  nlinarith [norm_nonneg (mkPhasor g s - semicircleCenter)]

lemma singlePhasor_mem_disk (τ ω : ℝ) (hτ : 0 < τ) (hω : 0 ≤ ω) :
    singlePhasor τ ω ∈ phasorDisk := by
  apply mkPhasor_mem_disk
  have h := (singlePhasor_semicircle τ ω hτ hω).1
  rw [h]

lemma mixturePhasor_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) (hsum : (∑ i, w i) = 1) :
    mixturePhasor w p = ∑ i, w i • p i := by
  unfold mixturePhasor Finset.centerMass
  rw [hsum, inv_one, one_smul]

end PHASOR
