/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000097
  version: 3
  submission_id: sub_942b2cd465a42e6f0099858c
  repo_commit: 0acdb2f1398a85ccd9d7bd1c5cd06af03545a2b4
  Source modules merged: Definitions.lean, Proofs/Moments.lean, Proofs/Ordering.lean, Proofs/Checks.lean, Statements.lean
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- ===== from Definitions.lean ===== -/
/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Definitions module / 定义模块.

  【中文】本模块给出理论卡涉及的对象与关系：
  * `MultiexponentialDecay` — 有限非负多指数衰减模型
    $I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$，其中 $a_i\ge0$、$\tau_i>0$ 且 $A=\sum_ia_i>0$；
  * `MultiexponentialDecay.intensity` — 衰减强度 $I(t)$；
  * `MultiexponentialDecay.totalAmplitude` / `firstMoment` / `secondMoment` —
    $A=\sum_ia_i$、$\sum_ia_i\tau_i$、$\sum_ia_i\tau_i^2$；
  * `MultiexponentialDecay.tauA` — 振幅加权平均寿命 $\tau_A=A^{-1}\sum_ia_i\tau_i$；
  * `MultiexponentialDecay.tauI` — 积分强度加权平均寿命
    $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$（按卡片以积分之比定义）；
  * `MultiexponentialDecay.weightVariance` — 以 $a_i/A$ 为权重的寿命方差
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2$；
  * `MultiexponentialDecay.UniformLifetime` — 「所有 $a_i>0$ 的组分具有相同 $\tau_i$」；
  * `lifetimeDimension` / `decayRateDimension` 与 `tauAQuantity` / `tauIQuantity` /
    `tauAInSeconds` — kernel `Dimension` / `Quantity` / `SIUnit` 的单位与量纲接口。

  [English] This module introduces the objects and relations of the Theory Card:
  * `MultiexponentialDecay` — the finite nonnegative multiexponential decay model
    $I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$ with $a_i\ge0$, $\tau_i>0$ and $A=\sum_ia_i>0$;
  * `MultiexponentialDecay.intensity` — the decay intensity $I(t)$;
  * `MultiexponentialDecay.totalAmplitude` / `firstMoment` / `secondMoment` —
    $A=\sum_ia_i$, $\sum_ia_i\tau_i$ and $\sum_ia_i\tau_i^2$;
  * `MultiexponentialDecay.tauA` — the amplitude-weighted mean lifetime
    $\tau_A=A^{-1}\sum_ia_i\tau_i$;
  * `MultiexponentialDecay.tauI` — the integrated-intensity-weighted mean lifetime
    $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$ (defined as the ratio of the two
    integrals, exactly as in the card);
  * `MultiexponentialDecay.weightVariance` — the variance of the lifetimes under the weights
    $a_i/A$, i.e. $\sum_i(a_i/A)(\tau_i-\tau_A)^2$;
  * `MultiexponentialDecay.UniformLifetime` — "every component with $a_i>0$ has the same
    $\tau_i$";
  * `lifetimeDimension` / `decayRateDimension` and `tauAQuantity` / `tauIQuantity` /
    `tauAInSeconds` — the unit and dimension interface to the kernel `Dimension` / `Quantity` /
    `SIUnit`.

  Kernel reuse / kernel 复用：`Dimension`、`Quantity`、`SIUnit`（`SIUnit.second`）来自
  `ChemLean.Kernel.Units`（其本身重新导出 `ChemLean.Kernel.Dimensions`），本工件不重写这些概念。
  分析性陈述直接作用在 `ℝ` 上（与 kernel `Quantity` 的 `.val` 投影一致），单位与参考态约定记录在
  manifest 的 `units_conventions` 中。卡片模型不含背景项与仪器卷积，因此本工件也不引入相应参数。
-/

namespace FLTMOM

open ChemLean.Kernel Real MeasureTheory Set

/-- The finite nonnegative multiexponential decay model of the Theory Card:
    `I(t) = ∑ i, a i * exp (-t / τ i)` with `a i ≥ 0`, `τ i > 0` and `A = ∑ i, a i > 0`.
    / 理论卡的有限非负多指数衰减模型：$I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$，
    其中 $a_i\ge0$、$\tau_i>0$ 且 $A=\sum_ia_i>0$。

    * `a` — the amplitudes $a_i$ (nonnegative);
    * `τ` — the component lifetimes $\tau_i$ (positive);
    * `ha` — $a_i\ge0$ for every component;
    * `hτ` — $\tau_i>0$ for every component;
    * `hA` — $A=\sum_ia_i>0$, so at least one component contributes. -/
structure MultiexponentialDecay (n : ℕ) where
  a : Fin n → ℝ
  τ : Fin n → ℝ
  ha : ∀ i, 0 ≤ a i
  hτ : ∀ i, 0 < τ i
  hA : 0 < ∑ i, a i

namespace MultiexponentialDecay

variable {n : ℕ}

/-- The decay intensity `I(t) = ∑ i, a i * exp (-t / τ i)`.
    / 衰减强度 $I(t)=\sum_i a_i e^{-t/\tau_i}$。 -/
noncomputable def intensity (M : MultiexponentialDecay n) (t : ℝ) : ℝ :=
  ∑ i, M.a i * Real.exp (-(t / M.τ i))

/-- The total amplitude `A = ∑ i, a i`. / 总振幅 $A=\sum_ia_i$。 -/
noncomputable def totalAmplitude (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i

/-- The first lifetime moment `∑ i, a i * τ i`, i.e. `∫₀^∞ I(t) dt`.
    / 一阶寿命矩 $\sum_i a_i\tau_i$，即 $\int_0^\infty I(t)\,dt$。 -/
noncomputable def firstMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * M.τ i

/-- The second lifetime moment `∑ i, a i * τ i ^ 2`, i.e. `∫₀^∞ t I(t) dt`.
    / 二阶寿命矩 $\sum_i a_i\tau_i^2$，即 $\int_0^\infty tI(t)\,dt$。 -/
noncomputable def secondMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * (M.τ i) ^ 2

/-- The amplitude-weighted mean lifetime `τ_A = A⁻¹ ∑ i, a i * τ i`.
    / 振幅加权平均寿命 $\tau_A=A^{-1}\sum_ia_i\tau_i$。 -/
noncomputable def tauA (M : MultiexponentialDecay n) : ℝ := M.firstMoment / M.totalAmplitude

/-- The integrated-intensity-weighted mean lifetime
    `τ_I = ∫₀^∞ t I(t) dt / ∫₀^∞ I(t) dt`, defined as the ratio of the two improper integrals.
    / 积分强度加权平均寿命 $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$，
    按卡片以两个反常积分之比定义。 -/
noncomputable def tauI (M : MultiexponentialDecay n) : ℝ :=
  (∫ t : ℝ in Ioi 0, t * M.intensity t) / (∫ t : ℝ in Ioi 0, M.intensity t)

/-- The variance of the lifetimes under the weights `a i / A`:
    `∑ i, (a i / A) * (τ i - τ_A) ^ 2`.
    / 以 $a_i/A$ 为权重的寿命方差 $\sum_i(a_i/A)(\tau_i-\tau_A)^2$。 -/
noncomputable def weightVariance (M : MultiexponentialDecay n) : ℝ :=
  ∑ i, (M.a i / M.totalAmplitude) * (M.τ i - M.tauA) ^ 2

/-- Every component with `a i > 0` has the same lifetime: `∀ i j, a i > 0 → a j > 0 → τ i = τ j`.
    / 所有 $a_i>0$ 的组分具有相同的 $\tau_i$：$\forall i\,j,\ a_i>0\to a_j>0\to\tau_i=\tau_j$。 -/
def UniformLifetime (M : MultiexponentialDecay n) : Prop :=
  ∀ i j, M.a i > 0 → M.a j > 0 → M.τ i = M.τ j

end MultiexponentialDecay

/-- SI dimension of a component lifetime (and of both mean lifetimes): time.
    / 组分寿命（以及两种平均寿命）的 SI 量纲：时间。 -/
def lifetimeDimension : Dimension := Dimension.time

/-- SI dimension of the decay rate `1 / τ_i`: inverse time.
    / 衰减速率 $1/\tau_i$ 的 SI 量纲：时间的倒数。 -/
def decayRateDimension : Dimension := -Dimension.time

/-- The decay rate has the kernel dimension of a frequency, `Dimension.frequency`.
    / 衰减速率的量纲等于 kernel 的频率量纲 `Dimension.frequency`。 -/
theorem decayRateDimension_eq_frequency : decayRateDimension = Dimension.frequency := by
  decide

/-- A lifetime has the kernel dimension of time, `Dimension.time`.
    / 寿命的量纲等于 kernel 的时间量纲 `Dimension.time`。 -/
theorem lifetimeDimension_eq_time : lifetimeDimension = Dimension.time := rfl

namespace MultiexponentialDecay

variable {n : ℕ}

/-- The amplitude-weighted mean lifetime as a kernel `Quantity` of dimension time.
    / 振幅加权平均寿命，表示为量纲为时间的 kernel `Quantity`。 -/
noncomputable def tauAQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauA⟩

/-- The integrated-intensity-weighted mean lifetime as a kernel `Quantity` of dimension time.
    / 积分强度加权平均寿命，表示为量纲为时间的 kernel `Quantity`。 -/
noncomputable def tauIQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauI⟩

theorem tauAQuantity_val (M : MultiexponentialDecay n) : (tauAQuantity M).val = M.tauA := rfl

theorem tauIQuantity_val (M : MultiexponentialDecay n) : (tauIQuantity M).val = M.tauI := rfl

/-- The amplitude-weighted mean lifetime expressed numerically in the kernel unit `SIUnit.second`.
    / 用 kernel 单位 `SIUnit.second` 表示的振幅加权平均寿命数值。 -/
noncomputable def tauAInSeconds (M : MultiexponentialDecay n) : ℝ :=
  SIUnit.second.valueIn (tauAQuantity M)

theorem tauAInSeconds_eq (M : MultiexponentialDecay n) : tauAInSeconds M = M.tauA := by
  unfold tauAInSeconds SIUnit.valueIn
  rw [tauAQuantity_val]
  simp [SIUnit.second]

end MultiexponentialDecay

end FLTMOM

/- ===== from Proofs/Moments.lean ===== -/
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

/- ===== from Proofs/Ordering.lean ===== -/
/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs.Ordering — Cauchy–Schwarz, the variance identity and the equality case
  / Cauchy–Schwarz、方差恒等式与等号情形。

  【中文】本模块证明卡片中次序关系部分：
  * `MultiexponentialDecay.firstMoment_pos` / `secondMoment_pos` — 两个矩严格为正；
  * `MultiexponentialDecay.weighted_cauchy_schwarz` — 加权 Cauchy–Schwarz 不等式
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$；
  * `MultiexponentialDecay.tauA_le_tauI` — $\tau_I\ge\tau_A$；
  * `MultiexponentialDecay.weightVariance_eq` — 权重方差的闭式
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$；
  * `MultiexponentialDecay.tauI_sub_tauA_eq` — 两者之差等于该非负方差除以
    $\sum_ia_i\tau_i/A$；
  * `MultiexponentialDecay.tauI_eq_tauA_iff_of_pos` / `tauI_eq_tauA_iff_uniform` —
    等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。

  [English] This module proves the ordering part of the card:
  * `MultiexponentialDecay.firstMoment_pos` / `secondMoment_pos` — both moments are strictly
    positive;
  * `MultiexponentialDecay.weighted_cauchy_schwarz` — the weighted Cauchy–Schwarz inequality
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$;
  * `MultiexponentialDecay.tauA_le_tauI` — $\tau_I\ge\tau_A$;
  * `MultiexponentialDecay.weightVariance_eq` — the closed form of the weighted variance
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$;
  * `MultiexponentialDecay.tauI_sub_tauA_eq` — the difference of the two averages is that
    nonnegative variance divided by $\sum_ia_i\tau_i/A$;
  * `MultiexponentialDecay.tauI_eq_tauA_iff_of_pos` / `tauI_eq_tauA_iff_uniform` — equality holds
    iff every component with $a_i>0$ has the same $\tau_i$.
-/

namespace FLTMOM

open Real MeasureTheory Set

namespace MultiexponentialDecay

variable {n : ℕ}

/-- At least one component has a strictly positive amplitude, because `A = ∑ i, a i > 0`.
    / 由于 $A=\sum_ia_i>0$，至少存在一个振幅严格为正的组分。 -/
theorem exists_pos_amplitude (M : MultiexponentialDecay n) : ∃ i, M.a i > 0 := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => M.ha j)).mp M.hA
  exact ⟨i, hi⟩

theorem totalAmplitude_pos (M : MultiexponentialDecay n) : 0 < M.totalAmplitude := M.hA

theorem totalAmplitude_ne_zero (M : MultiexponentialDecay n) : M.totalAmplitude ≠ 0 :=
  ne_of_gt M.totalAmplitude_pos

/-- `∑ i, a i * τ i > 0`. / $\sum_ia_i\tau_i>0$。 -/
theorem firstMoment_pos (M : MultiexponentialDecay n) : 0 < M.firstMoment := by
  obtain ⟨i, hi⟩ := M.exists_pos_amplitude
  unfold firstMoment
  exact Finset.sum_pos' (fun j _ => mul_nonneg (M.ha j) (M.hτ j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (M.hτ i)⟩

theorem firstMoment_ne_zero (M : MultiexponentialDecay n) : M.firstMoment ≠ 0 :=
  ne_of_gt M.firstMoment_pos

/-- `∑ i, a i * τ i ^ 2 > 0`. / $\sum_ia_i\tau_i^2>0$。 -/
theorem secondMoment_pos (M : MultiexponentialDecay n) : 0 < M.secondMoment := by
  obtain ⟨i, hi⟩ := M.exists_pos_amplitude
  unfold secondMoment
  exact Finset.sum_pos' (fun j _ => mul_nonneg (M.ha j) (sq_nonneg (M.τ j)))
    ⟨i, Finset.mem_univ i, mul_pos hi (sq_pos_of_pos (M.hτ i))⟩

/-- The weighted Cauchy–Schwarz inequality of the card:
    `(∑ i, a i * τ i) ^ 2 ≤ (∑ i, a i) * (∑ i, a i * τ i ^ 2)`.
    / 卡片所用的加权 Cauchy–Schwarz 不等式：
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$。 -/
theorem weighted_cauchy_schwarz (M : MultiexponentialDecay n) :
    M.firstMoment ^ 2 ≤ M.totalAmplitude * M.secondMoment := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (M.a i)) (fun i => Real.sqrt (M.a i) * M.τ i)
  have h1 : (∑ i : Fin n, Real.sqrt (M.a i) * (Real.sqrt (M.a i) * M.τ i)) = M.firstMoment := by
    unfold firstMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsqrt : Real.sqrt (M.a i) * Real.sqrt (M.a i) = M.a i := Real.mul_self_sqrt (M.ha i)
    calc Real.sqrt (M.a i) * (Real.sqrt (M.a i) * M.τ i)
        = (Real.sqrt (M.a i) * Real.sqrt (M.a i)) * M.τ i := by ring
      _ = M.a i * M.τ i := by rw [hsqrt]
  have h2 : (∑ i : Fin n, (Real.sqrt (M.a i)) ^ 2) = M.totalAmplitude := by
    unfold totalAmplitude
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (M.ha i)
  have h3 : (∑ i : Fin n, (Real.sqrt (M.a i) * M.τ i) ^ 2) = M.secondMoment := by
    unfold secondMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (M.ha i)]
  rw [h1, h2, h3] at h
  exact h

/-- The ordering of the card: `τ_A ≤ τ_I`.
    / 卡片的次序关系：$\tau_A\le\tau_I$。 -/
theorem tauA_le_tauI (M : MultiexponentialDecay n) : M.tauA ≤ M.tauI := by
  rw [M.tauI_eq_closed_form]
  unfold tauA
  rw [div_le_div_iff₀ M.totalAmplitude_pos M.firstMoment_pos]
  have h := M.weighted_cauchy_schwarz
  calc M.firstMoment * M.firstMoment
      = M.firstMoment ^ 2 := (sq M.firstMoment).symm
    _ ≤ M.totalAmplitude * M.secondMoment := h
    _ = M.secondMoment * M.totalAmplitude := mul_comm _ _

/-- The weighted variance of the lifetimes is nonnegative.
    / 寿命的加权方差非负。 -/
theorem weightVariance_nonneg (M : MultiexponentialDecay n) : 0 ≤ M.weightVariance := by
  unfold weightVariance
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (div_nonneg (M.ha i) M.totalAmplitude_pos.le) (sq_nonneg _)

/-- Closed form of the weighted variance:
    `∑ i, (a i / A) * (τ i - τ_A) ^ 2 = (A * ∑ i, a i * τ i ^ 2 - (∑ i, a i * τ i) ^ 2) / A ^ 2`.
    / 加权方差的闭式：
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$。 -/
theorem weightVariance_eq (M : MultiexponentialDecay n) :
    M.weightVariance =
      (M.totalAmplitude * M.secondMoment - M.firstMoment ^ 2) / M.totalAmplitude ^ 2 := by
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  have h1 : M.weightVariance = (∑ i, M.a i * (M.τ i - M.tauA) ^ 2) / M.totalAmplitude := by
    unfold weightVariance
    have hterm : ∀ i, (M.a i / M.totalAmplitude) * (M.τ i - M.tauA) ^ 2 =
        (M.a i * (M.τ i - M.tauA) ^ 2) / M.totalAmplitude := fun _ => by ring
    simp_rw [hterm]
    rw [← Finset.sum_div]
  rw [h1]
  have h2 : (∑ i, M.a i * (M.τ i - M.tauA) ^ 2) =
      M.secondMoment - 2 * M.tauA * M.firstMoment + M.tauA ^ 2 * M.totalAmplitude := by
    have hterm : ∀ i, M.a i * (M.τ i - M.tauA) ^ 2 =
        M.a i * (M.τ i) ^ 2 - 2 * M.tauA * (M.a i * M.τ i) + M.tauA ^ 2 * M.a i :=
      fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [h2]
  unfold tauA
  field_simp
  ring

/-- The difference of the two mean lifetimes is the nonnegative weighted variance divided by
    `∑ i, a i * τ i / A`, as stated in the card.
    / 两种平均寿命之差等于该非负加权方差除以 $\sum_ia_i\tau_i/A$（卡片原述）。 -/
theorem tauI_sub_tauA_eq (M : MultiexponentialDecay n) :
    M.tauI - M.tauA = M.weightVariance / (M.firstMoment / M.totalAmplitude) := by
  rw [M.tauI_eq_closed_form, M.weightVariance_eq]
  unfold tauA
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  have hS : M.firstMoment ≠ 0 := M.firstMoment_ne_zero
  field_simp

/-- Equality holds iff every component with `a i > 0` has `τ i = τ_A`.
    / 等号成立当且仅当每个 $a_i>0$ 的组分满足 $\tau_i=\tau_A$。 -/
theorem tauI_eq_tauA_iff_of_pos (M : MultiexponentialDecay n) :
    M.tauI = M.tauA ↔ ∀ i, M.a i > 0 → M.τ i = M.tauA := by
  have hdiff := M.tauI_sub_tauA_eq
  have hden : 0 < M.firstMoment / M.totalAmplitude := div_pos M.firstMoment_pos M.totalAmplitude_pos
  constructor
  · intro h i hi
    have hv : M.weightVariance = 0 := by
      have h0 : M.tauI - M.tauA = 0 := sub_eq_zero.mpr h
      rw [hdiff] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden)
    unfold weightVariance at hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (div_nonneg (M.ha j) M.totalAmplitude_pos.le) (sq_nonneg _))).mp hv
    have hi0 := hall i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with h1 | h2
    · rcases div_eq_zero_iff.mp h1 with h1 | h1
      · exact absurd h1 (ne_of_gt hi)
      · exact absurd h1 M.totalAmplitude_ne_zero
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro h
    have hv : M.weightVariance = 0 := by
      unfold weightVariance
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hai : M.a i > 0
      · rw [h i hai, sub_self]
        ring
      · have h0 : M.a i = 0 := le_antisymm (not_lt.mp hai) (M.ha i)
        rw [h0]
        ring
    have h0 : M.tauI - M.tauA = 0 := by rw [hdiff, hv, zero_div]
    exact sub_eq_zero.mp h0

/-- Under `UniformLifetime`, the amplitude-weighted mean lifetime equals the common lifetime of
    every contributing component. / 在 `UniformLifetime` 下，振幅加权平均寿命等于各贡献组分的共同寿命。 -/
theorem tauA_eq_of_uniform (M : MultiexponentialDecay n) (h : M.UniformLifetime) {i : Fin n}
    (hi : M.a i > 0) : M.tauA = M.τ i := by
  have hsum : M.firstMoment = M.τ i * M.totalAmplitude := by
    unfold firstMoment totalAmplitude
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : M.a j > 0
    · rw [h j i hj hi]
      ring
    · have h0 : M.a j = 0 := le_antisymm (not_lt.mp hj) (M.ha j)
      rw [h0]
      ring
  unfold tauA
  rw [hsum]
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  field_simp

/-- The equality case of the card: `τ_I = τ_A` iff every component with `a i > 0` has the same
    lifetime `τ i`. / 卡片的等号情形：$\tau_I=\tau_A$ 当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
theorem tauI_eq_tauA_iff_uniform (M : MultiexponentialDecay n) :
    M.tauI = M.tauA ↔ M.UniformLifetime := by
  rw [M.tauI_eq_tauA_iff_of_pos]
  constructor
  · intro h i j hi hj
    rw [h i hi, h j hj]
  · intro h i hi
    rw [M.tauA_eq_of_uniform h hi]

end MultiexponentialDecay

end FLTMOM

/- ===== from Proofs/Checks.lean ===== -/
/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs.Checks — non-vacuity and nontriviality checks / 非空性与非平凡性检验。

  【中文】本模块给出模型类的具体实例，并检验结论既非空也不退化为恒等式：
  * `twoComponent` — 双组分模型族 $(a_1,a_2;\tau_1,\tau_2)$，及其闭式
    `twoComponent_tauA` / `twoComponent_tauI`；
  * `twoComponentExample` — $a=(1,1)$、$\tau=(1,2)$：$\tau_A=3/2$、$\tau_I=5/3$，
    因此 `twoComponentExample_strict` 给出严格不等号 $\tau_A<\tau_I$；
  * `singleComponent` — 单组分模型族，及其闭式 `singleComponent_tauA` / `singleComponent_tauI`；
  * `singleComponentExample` — $a=(1)$、$\tau=(3)$：$\tau_A=\tau_I=3$，且
    `singleComponentExample_uniform` 表明等号情形确实可实现；
  * `model_nonempty` — 模型类非空。

  [English] This module provides concrete instances of the model class and checks that the
  conclusions are neither vacuous nor degenerate identities:
  * `twoComponent` — the two-component family $(a_1,a_2;\tau_1,\tau_2)$ with its closed forms
    `twoComponent_tauA` / `twoComponent_tauI`;
  * `twoComponentExample` — $a=(1,1)$, $\tau=(1,2)$: $\tau_A=3/2$ and $\tau_I=5/3$, so
    `twoComponentExample_strict` exhibits the strict inequality $\tau_A<\tau_I$;
  * `singleComponent` — the single-component family with its closed forms
    `singleComponent_tauA` / `singleComponent_tauI`;
  * `singleComponentExample` — $a=(1)$, $\tau=(3)$: $\tau_A=\tau_I=3$, and
    `singleComponentExample_uniform` shows that the equality case is realizable;
  * `model_nonempty` — the model class is nonempty.
-/

namespace FLTMOM

open Real MeasureTheory Set MultiexponentialDecay

/-- The two-component decay model with amplitudes `a₁, a₂` and lifetimes `τ₁, τ₂`.
    / 双组分衰减模型：振幅 $a_1,a_2$，寿命 $\tau_1,\tau_2$。 -/
def twoComponent (a₁ a₂ τ₁ τ₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hA : 0 < a₁ + a₂) : MultiexponentialDecay 2 where
  a := ![a₁, a₂]
  τ := ![τ₁, τ₂]
  ha := by intro i; fin_cases i <;> simp [ha₁, ha₂]
  hτ := by intro i; fin_cases i <;> simp [hτ₁, hτ₂]
  hA := by simp [Fin.sum_univ_two]; exact hA

/-- Closed form of `τ_A` for the two-component family.
    / 双组分族的 $\tau_A$ 闭式。 -/
theorem twoComponent_tauA {a₁ a₂ τ₁ τ₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hA : 0 < a₁ + a₂) :
    (twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauA = (a₁ * τ₁ + a₂ * τ₂) / (a₁ + a₂) := by
  unfold tauA firstMoment totalAmplitude
  simp [twoComponent, Fin.sum_univ_two]

/-- Closed form of `τ_I` for the two-component family.
    / 双组分族的 $\tau_I$ 闭式。 -/
theorem twoComponent_tauI {a₁ a₂ τ₁ τ₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hA : 0 < a₁ + a₂) :
    (twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauI =
      (a₁ * τ₁ ^ 2 + a₂ * τ₂ ^ 2) / (a₁ * τ₁ + a₂ * τ₂) := by
  rw [(twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauI_eq_closed_form]
  unfold secondMoment firstMoment
  simp [twoComponent, Fin.sum_univ_two]

/-- A concrete two-component decay: `a = (1, 1)`, `τ = (1, 2)`.
    / 一个具体的双组分衰减：$a=(1,1)$、$\tau=(1,2)$。 -/
def twoComponentExample : MultiexponentialDecay 2 :=
  twoComponent 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For `twoComponentExample`, `τ_A = 3 / 2`.
    / 对 `twoComponentExample`，$\tau_A=3/2$。 -/
theorem twoComponentExample_tauA : twoComponentExample.tauA = 3 / 2 := by
  unfold twoComponentExample
  rw [twoComponent_tauA]
  norm_num

/-- For `twoComponentExample`, `τ_I = 5 / 3`.
    / 对 `twoComponentExample`，$\tau_I=5/3$。 -/
theorem twoComponentExample_tauI : twoComponentExample.tauI = 5 / 3 := by
  unfold twoComponentExample
  rw [twoComponent_tauI]
  norm_num

/-- The ordering of the card can be strict: for `twoComponentExample`, `τ_A < τ_I`.
    / 卡片的次序关系可以取严格不等号：对 `twoComponentExample`，$\tau_A<\tau_I$。 -/
theorem twoComponentExample_strict : twoComponentExample.tauA < twoComponentExample.tauI := by
  rw [twoComponentExample_tauA, twoComponentExample_tauI]
  norm_num

/-- The single-component decay model with amplitude `a₁` and lifetime `τ₁`.
    / 单组分衰减模型：振幅 $a_1$，寿命 $\tau_1$。 -/
def singleComponent (a₁ τ₁ : ℝ) (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    MultiexponentialDecay 1 where
  a := ![a₁]
  τ := ![τ₁]
  ha := by intro i; fin_cases i; simp [ha₁]
  hτ := by intro i; fin_cases i; simp [hτ₁]
  hA := by simp; exact hA

/-- Closed form of `τ_A` for the single-component family: `τ_A = τ₁`.
    / 单组分族的 $\tau_A$ 闭式：$\tau_A=\tau_1$。 -/
theorem singleComponent_tauA {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauA = τ₁ := by
  unfold tauA firstMoment totalAmplitude
  simp [singleComponent]
  have ha₁0 : a₁ ≠ 0 := ne_of_gt hA
  field_simp

/-- Closed form of `τ_I` for the single-component family: `τ_I = τ₁`.
    / 单组分族的 $\tau_I$ 闭式：$\tau_I=\tau_1$。 -/
theorem singleComponent_tauI {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauI = τ₁ := by
  rw [(singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauI_eq_closed_form]
  unfold secondMoment firstMoment
  simp [singleComponent]
  have hτ₁0 : τ₁ ≠ 0 := ne_of_gt hτ₁
  have ha₁0 : a₁ ≠ 0 := ne_of_gt hA
  field_simp

/-- A concrete single-component decay: `a = (1)`, `τ = (3)`.
    / 一个具体的单组分衰减：$a=(1)$、$\tau=(3)$。 -/
def singleComponentExample : MultiexponentialDecay 1 :=
  singleComponent 1 3 (by norm_num) (by norm_num) (by norm_num)

theorem singleComponentExample_tauA : singleComponentExample.tauA = 3 := by
  unfold singleComponentExample
  rw [singleComponent_tauA]

theorem singleComponentExample_tauI : singleComponentExample.tauI = 3 := by
  unfold singleComponentExample
  rw [singleComponent_tauI]

/-- The equality case of the card is realizable: `τ_I = τ_A` for `singleComponentExample`.
    / 卡片的等号情形可以实现：对 `singleComponentExample`，$\tau_I=\tau_A$。 -/
theorem singleComponentExample_eq : singleComponentExample.tauI = singleComponentExample.tauA := by
  rw [singleComponentExample_tauI, singleComponentExample_tauA]

/-- Every single-component model satisfies `UniformLifetime`.
    / 每个单组分模型都满足 `UniformLifetime`。 -/
theorem singleComponent_uniform {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).UniformLifetime := by
  intro i j _ _
  rw [Subsingleton.elim i j]

/-- The model class is nonempty. / 模型类非空。 -/
theorem model_nonempty : Nonempty (MultiexponentialDecay 2) := ⟨twoComponentExample⟩

end FLTMOM

/- ===== from Statements.lean ===== -/
/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Statements module / 陈述模块.

  【中文】本模块把理论卡的陈述打包为命题，并给出主定理：
  * `IntegralMomentStatement` — $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$ 且
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$；
  * `ClosedFormStatement` — $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$；
  * `VarianceDifferenceStatement` — $\tau_I-\tau_A$ 等于以 $a_i/A$ 为权重的寿命方差除以
    $\sum_ia_i\tau_i/A$；
  * `OrderingStatement` — $\tau_I\ge\tau_A$；
  * `EqualityStatement` — 等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$；
  * `LifetimeMomentsStatement` — 上述五部分的合取；
  * `fltmom_main` — 主定理（`primary_declaration`）；
  * `fltmom_unpacked` — 不经模型结构、直接对原始振幅与寿命数组陈述同一结论的解包定理。

  [English] This module packages the Theory Card statements as propositions and proves the main
  theorems:
  * `IntegralMomentStatement` — $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$ and
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$;
  * `ClosedFormStatement` — $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$;
  * `VarianceDifferenceStatement` — $\tau_I-\tau_A$ equals the variance of the lifetimes under
    the weights $a_i/A$ divided by $\sum_ia_i\tau_i/A$;
  * `OrderingStatement` — $\tau_I\ge\tau_A$;
  * `EqualityStatement` — equality holds iff every component with $a_i>0$ has the same $\tau_i$;
  * `LifetimeMomentsStatement` — the conjunction of the five parts;
  * `fltmom_main` — the main theorem (`primary_declaration`);
  * `fltmom_unpacked` — the same conclusions stated directly for raw amplitude and lifetime
    arrays, without the model structure.
-/

namespace FLTMOM

open Real MeasureTheory Set MultiexponentialDecay

/-- Card statement, part 1: the two improper-integral moments of the decay.
    / 卡片陈述第一部分：衰减的两个反常积分矩。 -/
def IntegralMomentStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  (∫ t : ℝ in Ioi 0, M.intensity t = ∑ i, M.a i * M.τ i) ∧
  (∫ t : ℝ in Ioi 0, t * M.intensity t = ∑ i, M.a i * (M.τ i) ^ 2)

/-- Card statement, part 2: the closed form of the integrated-intensity-weighted mean lifetime.
    / 卡片陈述第二部分：积分强度加权平均寿命的闭式。 -/
def ClosedFormStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI = (∑ i, M.a i * (M.τ i) ^ 2) / (∑ j, M.a j * M.τ j)

/-- Card statement, part 3: the difference of the two averages is the weighted variance of the
    lifetimes divided by `∑ i, a i * τ i / A`.
    / 卡片陈述第三部分：两种平均值之差等于寿命的加权方差除以 $\sum_ia_i\tau_i/A$。 -/
def VarianceDifferenceStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI - M.tauA = M.weightVariance / ((∑ i, M.a i * M.τ i) / (∑ i, M.a i))

/-- Card statement, part 4: the ordering `τ_I ≥ τ_A`.
    / 卡片陈述第四部分：次序关系 $\tau_I\ge\tau_A$。 -/
def OrderingStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop := M.tauA ≤ M.tauI

/-- Card statement, part 5: equality holds iff every component with `a i > 0` has the same `τ i`.
    / 卡片陈述第五部分：等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
def EqualityStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI = M.tauA ↔ ∀ i j, M.a i > 0 → M.a j > 0 → M.τ i = M.τ j

/-- The bundled Theory Card statement for a finite nonnegative multiexponential decay.
    / 理论卡对有限非负多指数衰减的打包陈述。 -/
def LifetimeMomentsStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  IntegralMomentStatement M ∧ ClosedFormStatement M ∧ VarianceDifferenceStatement M ∧
  OrderingStatement M ∧ EqualityStatement M

/-- The two improper-integral moments of the decay.
    / 衰减的两个反常积分矩。 -/
theorem fltmom_integral_moments {n : ℕ} (M : MultiexponentialDecay n) :
    IntegralMomentStatement M :=
  ⟨M.integral_intensity, M.integral_mul_intensity⟩

/-- The closed form of `τ_I`.
    / `τ_I` 的闭式。 -/
theorem fltmom_closed_form {n : ℕ} (M : MultiexponentialDecay n) : ClosedFormStatement M :=
  M.tauI_eq_closed_form

/-- The difference `τ_I - τ_A` is the weighted variance divided by `∑ i, a i * τ i / A`.
    / $\tau_I-\tau_A$ 等于加权方差除以 $\sum_ia_i\tau_i/A$。 -/
theorem fltmom_variance_difference {n : ℕ} (M : MultiexponentialDecay n) :
    VarianceDifferenceStatement M :=
  M.tauI_sub_tauA_eq

/-- The ordering `τ_A ≤ τ_I`.
    / 次序关系 $\tau_A\le\tau_I$。 -/
theorem fltmom_ordering {n : ℕ} (M : MultiexponentialDecay n) : OrderingStatement M :=
  M.tauA_le_tauI

/-- The equality case: `τ_I = τ_A` iff all contributing components share one lifetime.
    / 等号情形：$\tau_I=\tau_A$ 当且仅当所有贡献组分共享同一寿命。 -/
theorem fltmom_equality_iff {n : ℕ} (M : MultiexponentialDecay n) : EqualityStatement M :=
  M.tauI_eq_tauA_iff_uniform

/-- Main theorem of the artifact (`primary_declaration`): for every finite nonnegative
    multiexponential decay `I(t) = ∑ i, a i * exp (-t / τ i)` with `a i ≥ 0`, `τ i > 0` and
    `A = ∑ i, a i > 0`, the two improper-integral moments equal `∑ i, a i * τ i` and
    `∑ i, a i * τ i ^ 2`, the integrated-intensity-weighted mean lifetime is
    `τ_I = ∑ i, a i * τ i ^ 2 / ∑ j, a j * τ j`, the difference `τ_I - τ_A` is the nonnegative
    variance of the lifetimes under the weights `a i / A` divided by `∑ i, a i * τ i / A`,
    `τ_A ≤ τ_I`, and equality holds iff every component with `a i > 0` has the same `τ i`.
    / 本工件主定理（`primary_declaration`）：对任意有限非负多指数衰减
    $I(t)=\sum_ia_ie^{-t/\tau_i}$（$a_i\ge0$、$\tau_i>0$、$A=\sum_ia_i>0$），两个反常积分矩分别等于
    $\sum_ia_i\tau_i$ 与 $\sum_ia_i\tau_i^2$，积分强度加权平均寿命为
    $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$，$\tau_I-\tau_A$ 等于以 $a_i/A$ 为权重的寿命非负方差
    除以 $\sum_ia_i\tau_i/A$，$\tau_A\le\tau_I$，且等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
theorem fltmom_main {n : ℕ} (M : MultiexponentialDecay n) : LifetimeMomentsStatement M :=
  ⟨fltmom_integral_moments M, fltmom_closed_form M, fltmom_variance_difference M,
    fltmom_ordering M, fltmom_equality_iff M⟩

/-- Unpacked version of the main theorem: the same conclusions stated directly for raw amplitude
    and lifetime arrays `a, τ : Fin n → ℝ`, with no model structure in the statement. This is the
    "unpacking" theorem required for structures that carry the card assumptions.
    / 主定理的解包版本：直接对原始振幅与寿命数组 $a,\tau:\mathrm{Fin}\,n\to\mathbb{R}$ 陈述同样的结论，
    陈述中不含模型结构；这是承载卡片假设的结构所必需的「解包」定理。 -/
theorem fltmom_unpacked {n : ℕ} (a τ : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hτ : ∀ i, 0 < τ i)
    (hA : 0 < ∑ i, a i) :
    let I : ℝ → ℝ := fun t => ∑ i, a i * Real.exp (-(t / τ i))
    let tauA : ℝ := (∑ i, a i * τ i) / (∑ i, a i)
    let tauI : ℝ := (∫ t : ℝ in Ioi 0, t * I t) / (∫ t : ℝ in Ioi 0, I t)
    (∫ t : ℝ in Ioi 0, I t = ∑ i, a i * τ i) ∧
    (∫ t : ℝ in Ioi 0, t * I t = ∑ i, a i * (τ i) ^ 2) ∧
    (tauI = (∑ i, a i * (τ i) ^ 2) / (∑ j, a j * τ j)) ∧
    (tauI - tauA = (∑ i, (a i / (∑ j, a j)) * (τ i - tauA) ^ 2) /
      ((∑ i, a i * τ i) / (∑ i, a i))) ∧
    (tauA ≤ tauI) ∧
    (tauI = tauA ↔ ∀ i j, a i > 0 → a j > 0 → τ i = τ j) := by
  have h := fltmom_main (MultiexponentialDecay.mk a τ ha hτ hA)
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end FLTMOM
