/-
  Proofs for the conditional-composition relation between TH-000255
  (AIEHET: finite heterogeneous local-decay model) and TH-000096 (PHASOR:
  fluorescence phasor universal semicircle).

  The bridge proved here is:

  * the left emission `I(t) = ∑ i, w i * exp (-(rate i * t))` is a finite
    normalized mixture of right single exponentials
    `PHASOR.decay (w i) (lifetime i) t` with `lifetime i = (rate i)⁻¹`,
    whenever every rate is positive;
  * by linearity of the two normalized-moment integrals and the right
    formulas `PHASOR.cosInt_formula` / `PHASOR.sinInt_formula`, the phasor of
    the left trace is the right-hand center of mass of the component
    single-exponential phasors, with *intensity-fraction* weights
    `α i = w i * τ i / ∑ j, w j * τ j`;
  * consequently `PHASOR.mixture_of_single_exponentials_mem_disk` and
    `PHASOR.mixture_of_single_exponentials_mem_convexHull` quantify over the
    left traces inside the positive-rate, nonnegative-frequency domain;
  * on the homogeneous subclass the left trace is exactly one right decay
    with `I0 = 1`, so the right main theorem
    `PHASOR.single_exponential_phasor_on_semicircle` applies verbatim;
  * on the heterogeneous subclass with `ω > 0` the trace phasor lies strictly
    inside the disk by strict convexity of the closed ball
    (`StrictConvex.sum_mem_interior`), which geometrically separates the
    left strict-variance criterion from the right boundary case.

  此处证明 TH-000255（AIEHET：有限异质局部衰减模型）与 TH-000096（PHASOR：荧光
  相量普适半圆）之间的条件组合关系。桥接内容：
  * 当每个速率都为正时，左轨迹 `I(t) = ∑ i, w i * exp (-(rate i * t))` 是右工件
    单指数 `PHASOR.decay (w i) (lifetime i) t`（`lifetime i = (rate i)⁻¹`）的有限
    归一化混合；
  * 由两个归一化矩积分的线性性与右工件公式 `PHASOR.cosInt_formula` /
    `PHASOR.sinInt_formula`，左轨迹的相量等于各分量单指数相量的右工件质心，权重为
    **强度分数权重** `α i = w i * τ i / ∑ j, w j * τ j`；
  * 于是 `PHASOR.mixture_of_single_exponentials_mem_disk` 与
    `PHASOR.mixture_of_single_exponentials_mem_convexHull` 在正速率、非负频率域内
    对左轨迹成立；
  * 在齐次子类上左轨迹恰是右工件 `I0 = 1` 的单指数衰减，因此右主定理
    `PHASOR.single_exponential_phasor_on_semicircle` 直接适用；
  * 在 `ω > 0` 的异质子类上，由闭球严格凸性
    （`StrictConvex.sum_mem_interior`）可得轨迹相量严格位于圆盘内部，从而把左工件
    的严格方差判据与右工件的边界情形几何地区分开。
-/
import Definitions
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.Convex

namespace ChemRelation

open AIEHET PHASOR MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Elementary bridge: positive-rate left models are right single-exponential
    mixtures -/

/-- On the positive-rate domain the lifetime parameter `τ i = (rate i)⁻¹` is
    strictly positive.

    在正速率域上寿命参数 `τ i = (rate i)⁻¹` 严格为正。 -/
lemma lifetime_pos (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (i : ι) :
    0 < lifetime M i := by
  unfold lifetime
  exact inv_pos.mpr (hrate i)

/-- Bridge lemma: the left emission is a finite sum of right single-exponential
    decays with amplitude `w i` and lifetime `(rate i)⁻¹`.

    桥接引理：左发射是右单指数衰减的有限和，振幅为 `w i`，寿命为 `(rate i)⁻¹`。 -/
lemma emission_eq_sum_decay (M : AIEHET.DecayModel ι) (hrate : PositiveRates M)
    (t : ℝ) :
    AIEHET.emission M t = ∑ i, PHASOR.decay (M.w i) (lifetime M i) t := by
  unfold AIEHET.emission PHASOR.decay
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold lifetime
  rw [div_eq_mul_inv, inv_inv]
  ring

/-- Pointwise real part of the right complex integrand, reused to transport the
    right integrability lemma to the real cosine integral.

    右复被积函数的逐点实部，用于把右工件的可积性引理搬到实余弦积分。 -/
lemma cf_re_eq (I0 τ ω t : ℝ) :
    (PHASOR.cf I0 τ ω t).re = PHASOR.decay I0 τ t * Real.cos (ω * t) := by
  unfold PHASOR.cf PHASOR.decay
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  have hre : ((PHASOR.alpha τ ω * (t : ℂ)).re) = -t / τ := by
    unfold PHASOR.alpha
    simp
    field_simp
  have him : ((PHASOR.alpha τ ω * (t : ℂ)).im) = ω * t := by
    unfold PHASOR.alpha
    simp
  rw [hre, him]
  ring

/-- Pointwise imaginary part of the right complex integrand.

    右复被积函数的逐点虚部。 -/
lemma cf_im_eq (I0 τ ω t : ℝ) :
    (PHASOR.cf I0 τ ω t).im = PHASOR.decay I0 τ t * Real.sin (ω * t) := by
  unfold PHASOR.cf PHASOR.decay
  rw [Complex.im_ofReal_mul, Complex.exp_im]
  have hre : ((PHASOR.alpha τ ω * (t : ℂ)).re) = -t / τ := by
    unfold PHASOR.alpha
    simp
    field_simp
  have him : ((PHASOR.alpha τ ω * (t : ℂ)).im) = ω * t := by
    unfold PHASOR.alpha
    simp
  rw [hre, him]
  ring

/-- Real integrability of `decay I0 τ t * cos (ω t)` on `(0, ∞)`, transported from
    `PHASOR.cf_integrable` by taking real parts.

    由 `PHASOR.cf_integrable` 取实部得到 `decay I0 τ t * cos (ω t)` 在
    `(0, ∞)` 上的实可积性。 -/
lemma integrableOn_decay_mul_cos (I0 τ ω : ℝ) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => PHASOR.decay I0 τ t * Real.cos (ω * t))
      (Set.Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (PHASOR.cf I0 τ ω t).re) (Set.Ioi 0) :=
    (PHASOR.cf_integrable I0 τ ω hτ).re
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact cf_re_eq I0 τ ω t

/-- Real integrability of `decay I0 τ t * sin (ω t)` on `(0, ∞)`.

    由 `PHASOR.cf_integrable` 取虚部得到 `decay I0 τ t * sin (ω t)` 在
    `(0, ∞)` 上的实可积性。 -/
lemma integrableOn_decay_mul_sin (I0 τ ω : ℝ) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => PHASOR.decay I0 τ t * Real.sin (ω * t))
      (Set.Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (PHASOR.cf I0 τ ω t).im) (Set.Ioi 0) :=
    (PHASOR.cf_integrable I0 τ ω hτ).im
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact cf_im_eq I0 τ ω t

/-- Real integrability of `decay I0 τ` on `(0, ∞)` (the `ω = 0` special case).

    `decay I0 τ` 在 `(0, ∞)` 上的实可积性（`ω = 0` 特例）。 -/
lemma integrableOn_decay (I0 τ : ℝ) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => PHASOR.decay I0 τ t) (Set.Ioi 0) := by
  simpa using integrableOn_decay_mul_cos I0 τ 0 hτ

/-- Real integrability of the left trace times `cos (ω t)`.

    左轨迹乘 `cos (ω t)` 的实可积性。 -/
lemma integrableOn_emission_mul_cos (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) :
    IntegrableOn (fun t : ℝ => AIEHET.emission M t * Real.cos (ω * t))
      (Set.Ioi 0) := by
  have hfun : (fun t : ℝ => AIEHET.emission M t * Real.cos (ω * t)) =
      fun t => ∑ i, PHASOR.decay (M.w i) (lifetime M i) t * Real.cos (ω * t) := by
    funext t
    rw [emission_eq_sum_decay M hrate t, Finset.sum_mul]
  rw [hfun]
  refine integrable_finsetSum Finset.univ (fun i _ => ?_)
  exact integrableOn_decay_mul_cos _ _ _ (lifetime_pos M hrate i)

/-- Real integrability of the left trace times `sin (ω t)`.

    左轨迹乘 `sin (ω t)` 的实可积性。 -/
lemma integrableOn_emission_mul_sin (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) :
    IntegrableOn (fun t : ℝ => AIEHET.emission M t * Real.sin (ω * t))
      (Set.Ioi 0) := by
  have hfun : (fun t : ℝ => AIEHET.emission M t * Real.sin (ω * t)) =
      fun t => ∑ i, PHASOR.decay (M.w i) (lifetime M i) t * Real.sin (ω * t) := by
    funext t
    rw [emission_eq_sum_decay M hrate t, Finset.sum_mul]
  rw [hfun]
  refine integrable_finsetSum Finset.univ (fun i _ => ?_)
  exact integrableOn_decay_mul_sin _ _ _ (lifetime_pos M hrate i)

/-! ## The trace phasor equals the right-hand intensity-fraction mixture -/

/-- The total intensity area of the left trace equals `∑ i, w i * τ i`.

    左轨迹的总强度面积等于 `∑ i, w i * τ i`。 -/
lemma traceNorm_eq (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) :
    traceNorm M = ∑ i, M.w i * lifetime M i := by
  have hfun : (fun t : ℝ => AIEHET.emission M t) =
      fun t => ∑ i, PHASOR.decay (M.w i) (lifetime M i) t :=
    funext (emission_eq_sum_decay M hrate)
  unfold traceNorm
  rw [hfun]
  rw [integral_finsetSum Finset.univ (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    exact PHASOR.decay_integral (M.w i) (lifetime M i) (lifetime_pos M hrate i)
  · exact integrableOn_decay _ _ (lifetime_pos M hrate _)

/-- The in-phase numerator of the left trace equals the sum of the right
    `PHASOR.cosInt` moments of the components.

    左轨迹的同相分子等于各分量右工件 `PHASOR.cosInt` 矩之和。 -/
lemma traceCos_eq (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) :
    traceCos M ω = ∑ i, PHASOR.cosInt (M.w i) (lifetime M i) ω := by
  have hfun : (fun t : ℝ => AIEHET.emission M t * Real.cos (ω * t)) =
      fun t => ∑ i, PHASOR.decay (M.w i) (lifetime M i) t * Real.cos (ω * t) := by
    funext t
    rw [emission_eq_sum_decay M hrate t, Finset.sum_mul]
  unfold traceCos
  rw [hfun]
  rw [integral_finsetSum Finset.univ (f := fun i t =>
    PHASOR.decay (M.w i) (lifetime M i) t * Real.cos (ω * t)) (fun i _ => ?_)]
  · rfl
  · exact integrableOn_decay_mul_cos _ _ _ (lifetime_pos M hrate _)

/-- The quadrature numerator of the left trace equals the sum of the right
    `PHASOR.sinInt` moments of the components.

    左轨迹的正交分子等于各分量右工件 `PHASOR.sinInt` 矩之和。 -/
lemma traceSin_eq (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) :
    traceSin M ω = ∑ i, PHASOR.sinInt (M.w i) (lifetime M i) ω := by
  have hfun : (fun t : ℝ => AIEHET.emission M t * Real.sin (ω * t)) =
      fun t => ∑ i, PHASOR.decay (M.w i) (lifetime M i) t * Real.sin (ω * t) := by
    funext t
    rw [emission_eq_sum_decay M hrate t, Finset.sum_mul]
  unfold traceSin
  rw [hfun]
  rw [integral_finsetSum Finset.univ (f := fun i t =>
    PHASOR.decay (M.w i) (lifetime M i) t * Real.sin (ω * t)) (fun i _ => ?_)]
  · rfl
  · exact integrableOn_decay_mul_sin _ _ _ (lifetime_pos M hrate _)

/-- Right `cosInt` computed as (amplitude × lifetime) × right `singleG`.

    把右 `cosInt` 写成（振幅 × 寿命）× 右 `singleG`。 -/
lemma cosInt_eq_weight_mul_singleG (I0 τ ω : ℝ) (hτ : 0 < τ) :
    PHASOR.cosInt I0 τ ω = I0 * τ * PHASOR.singleG τ ω := by
  rw [PHASOR.cosInt_formula I0 τ ω hτ]
  unfold PHASOR.singleG
  simp only [div_eq_mul_inv, one_div]
  ring

/-- Right `sinInt` computed as (amplitude × lifetime) × right `singleS`.

    把右 `sinInt` 写成（振幅 × 寿命）× 右 `singleS`。 -/
lemma sinInt_eq_weight_mul_singleS (I0 τ ω : ℝ) (hτ : 0 < τ) :
    PHASOR.sinInt I0 τ ω = I0 * τ * PHASOR.singleS τ ω := by
  rw [PHASOR.sinInt_formula I0 τ ω hτ]
  unfold PHASOR.singleS
  simp only [div_eq_mul_inv]
  ring

/-- The in-phase numerator written with amplitude-lifetime weights times
    `singleG`.

    用振幅-寿命权重乘以 `singleG` 表示同相分子。 -/
lemma traceCos_eq_weighted (M : AIEHET.DecayModel ι) (hrate : PositiveRates M)
    (ω : ℝ) :
    traceCos M ω =
      ∑ i, M.w i * lifetime M i * PHASOR.singleG (lifetime M i) ω := by
  rw [traceCos_eq M hrate ω]
  apply Finset.sum_congr rfl
  intro i _
  exact cosInt_eq_weight_mul_singleG _ _ _ (lifetime_pos M hrate i)

/-- The quadrature numerator written with amplitude-lifetime weights times
    `singleS`.

    用振幅-寿命权重乘以 `singleS` 表示正交分子。 -/
lemma traceSin_eq_weighted (M : AIEHET.DecayModel ι) (hrate : PositiveRates M)
    (ω : ℝ) :
    traceSin M ω =
      ∑ i, M.w i * lifetime M i * PHASOR.singleS (lifetime M i) ω := by
  rw [traceSin_eq M hrate ω]
  apply Finset.sum_congr rfl
  intro i _
  exact sinInt_eq_weight_mul_singleS _ _ _ (lifetime_pos M hrate i)

/-- The finite index type of a `DecayModel` is nonempty: the weights are
    positive and sum to `1`.

    `DecayModel` 的有限指标类型非空：权重为正且和为 `1`。 -/
lemma univ_nonempty (M : AIEHET.DecayModel ι) :
    (Finset.univ : Finset ι).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∑ i : ι, M.w i = 0 := by simp [h]
  have hw := M.w_sum
  rw [hzero] at hw
  exact one_ne_zero hw.symm

/-- The total intensity area of the left trace is strictly positive: the
    weights sum to `1`, so the index type is nonempty, and every term
    `w i * τ i` is positive.

    左轨迹的总强度面积严格为正：权重和为 `1`，故指标类型非空，且每一项
    `w i * τ i` 都为正。 -/
lemma traceNorm_pos (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) :
    0 < traceNorm M := by
  rw [traceNorm_eq M hrate]
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∑ i : ι, M.w i = 0 := by simp [h]
    have hw := M.w_sum
    rw [hzero] at hw
    exact one_ne_zero hw.symm
  exact Finset.sum_pos
    (fun i _ => mul_pos (M.w_pos i) (lifetime_pos M hrate i)) hne

/-- Coefficient `∑ i, w i * τ i` of `traceNorm` is strictly positive.

    `traceNorm` 的系数 `∑ i, w i * τ i` 严格为正。 -/
lemma intensityWeightSum_pos (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) :
    0 < ∑ i, M.w i * lifetime M i := by
  rw [← traceNorm_eq M hrate]
  exact traceNorm_pos M hrate


/-! ## The trace phasor is the right-hand intensity-fraction mixture -/

/-- The intensity-fraction weights sum to `1`.

    强度分数权重之和为 `1`。 -/
lemma intensityFraction_sum (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) :
    ∑ i, intensityFraction M i = 1 := by
  unfold intensityFraction
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (intensityWeightSum_pos M hrate))

/-- The intensity-fraction weights are nonnegative.

    强度分数权重非负。 -/
lemma intensityFraction_nonneg (M : AIEHET.DecayModel ι) (hrate : PositiveRates M)
    (i : ι) :
    0 ≤ intensityFraction M i := by
  unfold intensityFraction
  exact div_nonneg
    (mul_nonneg (le_of_lt (M.w_pos i)) (le_of_lt (lifetime_pos M hrate i)))
    (le_of_lt (intensityWeightSum_pos M hrate))

/-- Every intensity-fraction weight is strictly positive.

    每个强度分数权重严格为正。 -/
lemma intensityFraction_pos (M : AIEHET.DecayModel ι) (hrate : PositiveRates M)
    (i : ι) :
    0 < intensityFraction M i := by
  unfold intensityFraction
  exact div_pos (mul_pos (M.w_pos i) (lifetime_pos M hrate i))
    (intensityWeightSum_pos M hrate)

/-- A finite weighted sum of phasors with coordinate sums:
    `mkPhasor (∑ α i * a i) (∑ α i * b i) = ∑ α i • mkPhasor (a i) (b i)`.

    相量的有限加权和坐标公式。 -/
lemma mkPhasor_sum {κ : Type*} [Fintype κ] (α a b : κ → ℝ) :
    PHASOR.mkPhasor (∑ i, α i * a i) (∑ i, α i * b i) =
      ∑ i, α i • PHASOR.mkPhasor (a i) (b i) := by
  ext j
  fin_cases j <;>
    simp [PHASOR.mkPhasor, Finset.sum_apply, PHASOR.phasorG, PHASOR.phasorS]

/-- The same coordinate formula expressed with right `singleG`/`singleS` and
    right `singlePhasor`.

    同一坐标公式用右工件 `singleG`/`singleS` 与 `singlePhasor` 表示。 -/
lemma mkPhasor_sum_single {κ : Type*} [Fintype κ] (α : κ → ℝ) (τ : κ → ℝ) (ω : ℝ) :
    PHASOR.mkPhasor (∑ i, α i * PHASOR.singleG (τ i) ω)
        (∑ i, α i * PHASOR.singleS (τ i) ω) =
      ∑ i, α i • PHASOR.singlePhasor (τ i) ω := by
  simpa [PHASOR.singlePhasor] using
    mkPhasor_sum α (fun i => PHASOR.singleG (τ i) ω)
      (fun i => PHASOR.singleS (τ i) ω)

/-- **Main bridge identity.**  On the positive-rate domain the phasor of the
    left heterogeneous trace is exactly the right-hand center of mass of the
    component single-exponential phasors with intensity-fraction weights
    `α i = w i * τ i / ∑ j, w j * τ j`.

    **主桥恒等式。** 在正速率域上，左异质轨迹的相量恰是各分量单指数相量以强度
    分数权重 `α i = w i * τ i / ∑ j, w j * τ j` 构成的右工件质心。 -/
lemma tracePhasor_eq_mixturePhasor [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) :
    tracePhasor M ω =
      PHASOR.mixturePhasor (intensityFraction M)
        (fun i => PHASOR.singlePhasor (lifetime M i) ω) := by
  have hg : traceCos M ω / traceNorm M =
      ∑ i, intensityFraction M i * PHASOR.singleG (lifetime M i) ω := by
    rw [traceCos_eq_weighted M hrate ω, traceNorm_eq M hrate, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold intensityFraction
    ring
  have hs : traceSin M ω / traceNorm M =
      ∑ i, intensityFraction M i * PHASOR.singleS (lifetime M i) ω := by
    rw [traceSin_eq_weighted M hrate ω, traceNorm_eq M hrate, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold intensityFraction
    ring
  unfold tracePhasor
  rw [hg, hs]
  rw [PHASOR.mixturePhasor_eq_sum _ _ (intensityFraction_sum M hrate)]
  exact mkPhasor_sum_single (intensityFraction M) (lifetime M) ω

/-- **Right mixture-disk theorem transported to the left trace.**  For every
    positive-rate left model and every `ω ≥ 0`, the trace phasor lies in the
    right universal disk; the proof is the right theorem
    `PHASOR.mixture_of_single_exponentials_mem_disk` applied to the
    intensity-fraction weights.

    **右混合圆盘定理搬运到左轨迹。** 对任意正速率左模型与 `ω ≥ 0`，轨迹相量位于
    右工件普适圆盘内；证明是把右定理
    `PHASOR.mixture_of_single_exponentials_mem_disk` 应用于强度分数权重。 -/
lemma tracePhasor_mem_disk [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) (hω : 0 ≤ ω) :
    tracePhasor M ω ∈ PHASOR.phasorDisk := by
  rw [tracePhasor_eq_mixturePhasor M hrate ω]
  exact PHASOR.mixture_of_single_exponentials_mem_disk (intensityFraction M)
    (fun i => lifetime M i) (fun _ => ω) (intensityFraction_nonneg M hrate)
    (intensityFraction_sum M hrate) (lifetime_pos M hrate) (fun _ => hω)

/-- **Right convex-hull theorem transported to the left trace.**  The trace
    phasor lies in the convex hull of the component single-exponential
    phasors, by `PHASOR.mixture_of_single_exponentials_mem_convexHull`.

    **右凸包定理搬运到左轨迹。** 轨迹相量位于各分量单指数相量的凸包内，由
    `PHASOR.mixture_of_single_exponentials_mem_convexHull` 得到。 -/
lemma tracePhasor_mem_convexHull [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) :
    tracePhasor M ω ∈
      convexHull ℝ (Set.range fun i => PHASOR.singlePhasor (lifetime M i) ω) := by
  rw [tracePhasor_eq_mixturePhasor M hrate ω]
  exact PHASOR.mixture_of_single_exponentials_mem_convexHull (intensityFraction M)
    (fun i => lifetime M i) (fun _ => ω) (intensityFraction_nonneg M hrate)
    (intensityFraction_sum M hrate)

/-! ## Homogeneous case: the left trace is a right single exponential -/

/-- On the homogeneous subclass the left emission is exactly the right
    single-exponential decay with `I0 = 1` and lifetime `(rate i0)⁻¹`.

    在齐次子类上，左发射恰是右工件 `I0 = 1`、寿命为 `(rate i0)⁻¹` 的单指数衰减。 -/
lemma emission_eq_decay_of_homogeneous (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (i0 : ι) (hh : Homogeneous M) (t : ℝ) :
    AIEHET.emission M t = PHASOR.decay 1 (lifetime M i0) t := by
  rw [emission_eq_sum_decay M hrate t]
  have hτ : ∀ i, lifetime M i = lifetime M i0 := by
    intro i
    unfold lifetime
    rw [hh i i0]
  calc
    ∑ i, PHASOR.decay (M.w i) (lifetime M i) t
        = ∑ i, M.w i * Real.exp (-t / lifetime M i0) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold PHASOR.decay
          rw [hτ i]
    _ = (∑ i, M.w i) * Real.exp (-t / lifetime M i0) := by
          rw [Finset.sum_mul]
    _ = 1 * Real.exp (-t / lifetime M i0) := by
          have hw := M.w_sum
          rw [hw]
    _ = PHASOR.decay 1 (lifetime M i0) t := rfl

/-- On the homogeneous subclass the trace phasor equals the right measured
    phasor of the matching single exponential (`I0 = 1`, `τ = (rate i0)⁻¹`).

    在齐次子类上，轨迹相量等于匹配单指数（`I0 = 1`、`τ = (rate i0)⁻¹`）的右工件
    测量相量。 -/
lemma tracePhasor_eq_measured_of_homogeneous [DecidableEq ι]
    (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) (i0 : ι)
    (hh : Homogeneous M) :
    tracePhasor M ω = PHASOR.measuredPhasor 1 (lifetime M i0) ω := by
  have hfun : (fun t : ℝ => AIEHET.emission M t) =
      fun t => PHASOR.decay 1 (lifetime M i0) t :=
    funext (emission_eq_decay_of_homogeneous M hrate i0 hh)
  have hfun_cos : (fun t : ℝ => AIEHET.emission M t * Real.cos (ω * t)) =
      fun t => PHASOR.decay 1 (lifetime M i0) t * Real.cos (ω * t) := by
    funext t
    rw [emission_eq_decay_of_homogeneous M hrate i0 hh]
  have hfun_sin : (fun t : ℝ => AIEHET.emission M t * Real.sin (ω * t)) =
      fun t => PHASOR.decay 1 (lifetime M i0) t * Real.sin (ω * t) := by
    funext t
    rw [emission_eq_decay_of_homogeneous M hrate i0 hh]
  unfold tracePhasor traceCos traceSin traceNorm PHASOR.measuredPhasor
  unfold PHASOR.cosInt PHASOR.sinInt PHASOR.normInt
  rw [hfun, hfun_cos, hfun_sin]

/-- On the homogeneous subclass the trace phasor equals the right ideal
    `PHASOR.singlePhasor` of the matching lifetime.

    在齐次子类上，轨迹相量等于匹配寿命的右工件理想 `PHASOR.singlePhasor`。 -/
lemma tracePhasor_eq_single_of_homogeneous [DecidableEq ι]
    (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) (i0 : ι)
    (hh : Homogeneous M) :
    tracePhasor M ω = PHASOR.singlePhasor (lifetime M i0) ω := by
  rw [tracePhasor_eq_measured_of_homogeneous M hrate ω i0 hh]
  exact PHASOR.single_exponential_phasor_eq 1 (lifetime M i0) ω
    (by norm_num) (lifetime_pos M hrate i0)

/-- **Homogeneous case: the right main theorem applies verbatim.**  If the left
    model is homogeneous, then the trace phasor satisfies the right main
    theorem `PHASOR.single_exponential_phasor_on_semicircle` with `I0 = 1` and
    `τ = (rate i0)⁻¹`: it lies on the upper semicircle `(g - 1/2)² + s² = 1/4`
    with `0 < g ≤ 1`, `s ≥ 0`.

    **齐次情形：右主定理逐字适用。** 若左模型齐次，则轨迹相量以 `I0 = 1`、
    `τ = (rate i0)⁻¹` 满足右主定理 `PHASOR.single_exponential_phasor_on_semicircle`：
    位于上半半圆 `(g - 1/2)² + s² = 1/4` 且 `0 < g ≤ 1`、`s ≥ 0`。 -/
lemma onSemicircle_of_homogeneous [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) (hω : 0 ≤ ω) (hh : Homogeneous M) :
    OnUniversalSemicircle (tracePhasor M ω) := by
  obtain ⟨i0, _⟩ := univ_nonempty M
  rw [tracePhasor_eq_measured_of_homogeneous M hrate ω i0 hh]
  have h := PHASOR.single_exponential_phasor_on_semicircle 1 (lifetime M i0) ω
    (by norm_num) (lifetime_pos M hrate i0) hω
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## Strict convexity: heterogeneous traces are strictly inside the disk -/

/-- `singleG` is injective in the lifetime on the positive lifetime and positive
    frequency domain.

    在正寿命与正频率域上 `singleG` 对寿命是单射。 -/
lemma singleG_inj_of_pos {τ₁ τ₂ ω : ℝ} (hω : 0 < ω) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (h : PHASOR.singleG τ₁ ω = PHASOR.singleG τ₂ ω) : τ₁ = τ₂ := by
  unfold PHASOR.singleG at h
  have d1 : (0 : ℝ) < 1 + (ω * τ₁) ^ 2 := by positivity
  have d2 : (0 : ℝ) < 1 + (ω * τ₂) ^ 2 := by positivity
  have hcross := (div_eq_div_iff d1.ne' d2.ne').mp h
  have hsq : (ω * τ₁) ^ 2 = (ω * τ₂) ^ 2 := by linarith
  have hp1 : 0 ≤ ω * τ₁ := by positivity
  have hp2 : 0 ≤ ω * τ₂ := by positivity
  have heq : ω * τ₁ = ω * τ₂ := (sq_eq_sq₀ hp1 hp2).mp hsq
  exact mul_left_cancel₀ hω.ne' heq

/-- `singlePhasor` is injective in the lifetime on the positive lifetime and
    positive frequency domain.

    在正寿命与正频率域上 `singlePhasor` 对寿命是单射。 -/
lemma singlePhasor_inj_of_pos {τ₁ τ₂ ω : ℝ} (hω : 0 < ω) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂)
    (h : PHASOR.singlePhasor τ₁ ω = PHASOR.singlePhasor τ₂ ω) : τ₁ = τ₂ := by
  have hg : PHASOR.singleG τ₁ ω = PHASOR.singleG τ₂ ω := by
    have := congrArg PHASOR.phasorG h
    simpa [PHASOR.phasorG, PHASOR.singlePhasor, PHASOR.mkPhasor] using this
  exact singleG_inj_of_pos hω hτ₁ hτ₂ hg

/-- The coordinate expression of a phasor.

    相量的坐标复原。 -/
lemma mkPhasor_phasorG_phasorS (p : PHASOR.Phasor) :
    PHASOR.mkPhasor (PHASOR.phasorG p) (PHASOR.phasorS p) = p := by
  ext j
  fin_cases j <;> simp [PHASOR.mkPhasor, PHASOR.phasorG, PHASOR.phasorS]

/-- Membership in the open ball of radius `1/2` around `(1/2, 0)` is exactly
    the strict quadratic inequality defining the interior of the universal disk.

    以 `(1/2, 0)` 为圆心、半径 `1/2` 的开球成员性恰是普适圆盘内部的严格二次不等式。 -/
lemma mem_ball_iff_insideUniversalDisk (p : PHASOR.Phasor) :
    p ∈ Metric.ball PHASOR.semicircleCenter (1 / 2) ↔ InsideUniversalDisk p := by
  have hnorm : ‖p - PHASOR.semicircleCenter‖ ^ 2 =
      (PHASOR.phasorG p - 1 / 2) ^ 2 + (PHASOR.phasorS p) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, PHASOR.semicircleCenter, PHASOR.phasorG, PHASOR.phasorS,
      PHASOR.mkPhasor, sub_eq_add_neg]
  rw [Metric.mem_ball, dist_eq_norm]
  unfold InsideUniversalDisk
  constructor
  · intro h
    have h2 : ‖p - PHASOR.semicircleCenter‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (p - PHASOR.semicircleCenter)]
    rw [hnorm] at h2
    linarith
  · intro h
    have h2 : ‖p - PHASOR.semicircleCenter‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hnorm]
      linarith
    nlinarith [norm_nonneg (p - PHASOR.semicircleCenter)]

/-- **Heterogeneous traces are strictly inside the right disk.**  For `ω > 0`
    and two distinct local rates, the trace phasor lies strictly inside the
    universal disk, because it is a convex combination of two distinct points
    of the circle with positive weights and the closed ball is strictly convex.

    **异质轨迹严格位于右圆盘内部。** 当 `ω > 0` 且存在两个不同局部速率时，轨迹
    相量是两个不同圆周点的正权重凸组合，而闭球严格凸，故其严格位于圆盘内部。 -/
lemma inside_of_heterogeneous [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) (hω : 0 < ω) (hhet : Heterogeneous M) :
    InsideUniversalDisk (tracePhasor M ω) := by
  obtain ⟨i, j, hij⟩ := hhet
  have hαsum : ∑ k, intensityFraction M k = 1 := intensityFraction_sum M hrate
  have hαnn : ∀ k, 0 ≤ intensityFraction M k :=
    fun k => intensityFraction_nonneg M hrate k
  have hαi : intensityFraction M i ≠ 0 :=
    ne_of_gt (intensityFraction_pos M hrate i)
  have hαj : intensityFraction M j ≠ 0 :=
    ne_of_gt (intensityFraction_pos M hrate j)
  have hτij : lifetime M i ≠ lifetime M j := by
    intro h
    exact hij (inv_inj.mp h)
  have hpij : PHASOR.singlePhasor (lifetime M i) ω ≠
      PHASOR.singlePhasor (lifetime M j) ω := by
    intro h
    exact hτij (singlePhasor_inj_of_pos hω (lifetime_pos M hrate i)
      (lifetime_pos M hrate j) h)
  have hdisk : ∀ k, PHASOR.singlePhasor (lifetime M k) ω ∈ PHASOR.phasorDisk :=
    fun k => PHASOR.singlePhasor_mem_disk _ _ (lifetime_pos M hrate k) hω.le
  have hs : StrictConvex ℝ PHASOR.phasorDisk :=
    strictConvex_closedBall ℝ PHASOR.semicircleCenter (1 / 2)
  have hcent : ∑ k, intensityFraction M k • PHASOR.singlePhasor (lifetime M k) ω ∈
      interior PHASOR.phasorDisk :=
    hs.sum_mem_interior (fun k _ => hαnn k) (by simpa using hαsum)
      (Finset.mem_univ i) (Finset.mem_univ j) hpij hαi hαj (fun k _ => hdisk k)
  unfold PHASOR.phasorDisk at hcent
  rw [interior_closedBall PHASOR.semicircleCenter (by norm_num)] at hcent
  have htr : tracePhasor M ω =
      ∑ k, intensityFraction M k • PHASOR.singlePhasor (lifetime M k) ω := by
    rw [tracePhasor_eq_mixturePhasor M hrate ω,
      PHASOR.mixturePhasor_eq_sum _ _ hαsum]
  rw [htr]
  exact (mem_ball_iff_insideUniversalDisk _).mp hcent

/-- **Circle criterion equivalence.**  For `ω > 0` the trace phasor lies on the
    universal circle exactly when the left model is homogeneous.  Thus on the
    bridged domain the left zero-variance criterion and the right boundary
    criterion are equivalent.

    **圆周判据等价。** 当 `ω > 0` 时，轨迹相量位于普适圆周当且仅当左模型齐次。
    因此在桥接域上，左工件的零方差判据与右工件的边界判据等价。 -/
lemma onCircle_iff_homogeneous [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) (hω : 0 < ω) :
    OnUniversalCircle (tracePhasor M ω) ↔ Homogeneous M := by
  constructor
  · intro hcirc
    by_contra hh
    have hhet : Heterogeneous M := by
      by_contra h
      apply hh
      intro i j
      by_contra hij
      exact h ⟨i, j, hij⟩
    have hinside := inside_of_heterogeneous M hrate ω hω hhet
    unfold OnUniversalCircle at hcirc
    unfold InsideUniversalDisk at hinside
    linarith
  · intro hh
    exact (onSemicircle_of_homogeneous M hrate ω hω.le hh).1

/-- **Degenerate frequency boundary.**  At `ω = 0` every trace phasor is
    `(1, 0)` on the circle regardless of heterogeneity, so the strictness
    implication `0 < ω → Heterogeneous → strictly inside` cannot be strengthened
    to `ω ≥ 0`.  This is the boundary point of the bridge domain.

    **频率退化边界。** 当 `ω = 0` 时，无论是否异质，轨迹相量都是圆周上的 `(1, 0)`，
    因此严格性蕴含 `0 < ω → Heterogeneous → 严格内部` 不能加强为 `ω ≥ 0`。
    这是桥接域的边界点。 -/
lemma tracePhasor_zero [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) :
    tracePhasor M 0 = PHASOR.mkPhasor 1 0 := by
  rw [tracePhasor_eq_mixturePhasor M hrate 0]
  have hconst : ∀ i, PHASOR.singlePhasor (lifetime M i) 0 =
      PHASOR.mkPhasor 1 0 := by
    intro i
    simp [PHASOR.singlePhasor, PHASOR.singleG, PHASOR.singleS, PHASOR.mkPhasor]
  have hfun : (fun i => PHASOR.singlePhasor (lifetime M i) 0) =
      fun _ => PHASOR.mkPhasor 1 0 := funext hconst
  rw [hfun]
  unfold PHASOR.mixturePhasor
  exact Finset.centerMass_const
    (by rw [intensityFraction_sum M hrate]; norm_num) _

end

end ChemRelation

