/-
  Accepted interface copy of TH-000096 (PHASOR): Fluorescence Phasor
  Universal Semicircle, version 3, submission sub_96b5e50d1b3111b851bfe80b,
  repo commit 0fee86caedfb738aa15a0dcb495da8613a4938cb.

  Declaration names and signatures are copied verbatim from the accepted
  artifact modules `Definitions`, `Proofs`, `Statements`; only the module
  imports are merged into one file so the interface can be imported next to
  the left interface without module-name collisions.  No declaration is
  altered.

  已接受接口副本：TH-000096（PHASOR），版本 3，提交
  sub_96b5e50d1b3111b851bfe80b。声明名与签名逐字复制自已接受工件的模块
  `Definitions`、`Proofs`、`Statements`；仅把模块导入合并到单一文件，以便与左接口
  一起导入而不发生模块名冲突。未改动任何声明。
  theory_no: TH-000096
  version: 3
  submission_id: sub_96b5e50d1b3111b851bfe80b
  repo_commit: 0fee86caedfb738aa15a0dcb495da8613a4938cb
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import ChemLean.Kernel.Units

/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Definitions module.

  The card considers a single-exponential fluorescence decay
  `I(t) = I₀ exp(-t/τ)` with `τ > 0`, a modulation angular frequency `ω`,
  and the frequency-domain phasor
    `g = ∫₀^∞ I(t) cos(ωt) dt / ∫₀^∞ I(t) dt`,
    `s = ∫₀^∞ I(t) sin(ωt) dt / ∫₀^∞ I(t) dt`.
  We formalize the two normalized moments as `cosInt` and `sinInt`, the
  normalizing integral as `normInt`, and the resulting point in `ℝ²` as a
  `Phasor`.  The universal semicircle is the closed disk centered at
  `(1/2, 0)` with radius `1/2`.

  The only kernel object used is `ChemLean.Kernel.QuantityConvention`, which
  records the dimensionless convention and the requirement that instrument
  response and background are removed before using the ideal phasor.

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，定义模块。

  理论卡考虑单指数荧光衰减 `I(t) = I₀ exp(-t/τ)`（`τ > 0`）、调制角频率 `ω`
  以及频率域相量
    `g = ∫₀^∞ I(t) cos(ωt) dt / ∫₀^∞ I(t) dt`，
    `s = ∫₀^∞ I(t) sin(ωt) dt / ∫₀^∞ I(t) dt`。
  本模块把两个归一化矩形式化为 `cosInt`、`sinInt`，把归一化积分形式化为
  `normInt`，把所得点形式化为 `ℝ²` 中的 `Phasor`。普适半圆取为以 `(1/2,0)`
  为圆心、半径为 `1/2` 的闭圆盘。

  共享 kernel 只复用 `ChemLean.Kernel.QuantityConvention`，用于记录无量纲约定
  以及“使用理想衰减结论前必须扣除仪器响应和背景”的约定。
-/

open Real Set Filter
open scoped Topology

namespace PHASOR

/-- The phasor plane `ℝ²` with its Euclidean (`L²`) norm. -/
abbrev Phasor : Type := EuclideanSpace ℝ (Fin 2)

/-- Build a phasor from its real and imaginary frequency-domain components. -/
noncomputable def mkPhasor (g s : ℝ) : Phasor := !₂[g, s]

/-- The `g` (real, in-phase) component of a phasor. -/
noncomputable def phasorG (p : Phasor) : ℝ := p 0

/-- The `s` (imaginary, out-of-phase) component of a phasor. -/
noncomputable def phasorS (p : Phasor) : ℝ := p 1

/-- Center `(1/2, 0)` of the universal semicircle. -/
noncomputable def semicircleCenter : Phasor := mkPhasor (1 / 2) 0

/-- Closed disk of radius `1/2` centered at `(1/2, 0)`. -/
noncomputable def phasorDisk : Set Phasor := Metric.closedBall semicircleCenter (1 / 2)

/-- Complex frequency variable `α = -1/τ + iω` used for the Fourier–Laplace
    integral of the single exponential. -/
noncomputable def alpha (τ ω : ℝ) : ℂ := (-1 / (τ : ℂ)) + (ω : ℂ) * Complex.I

/-- The single-exponential fluorescence decay `I(t) = I₀ exp(-t/τ)`. -/
noncomputable def decay (I0 τ : ℝ) (t : ℝ) : ℝ := I0 * Real.exp (-t / τ)

/-- Normalizing integral `∫₀^∞ I(t) dt`. -/
noncomputable def normInt (I0 τ : ℝ) : ℝ := ∫ t : ℝ in Ioi 0, decay I0 τ t

/-- In-phase moment `∫₀^∞ I(t) cos(ωt) dt`. -/
noncomputable def cosInt (I0 τ ω : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, decay I0 τ t * Real.cos (ω * t)

/-- Out-of-phase moment `∫₀^∞ I(t) sin(ωt) dt`. -/
noncomputable def sinInt (I0 τ ω : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, decay I0 τ t * Real.sin (ω * t)

/-- Complex integrand whose real and imaginary parts are the two moments. -/
noncomputable def cf (I0 τ ω : ℝ) (t : ℝ) : ℂ :=
  (I0 : ℂ) * Complex.exp (alpha τ ω * (t : ℂ))

/-- The measured phasor `(g, s)` obtained from the two normalized moments. -/
noncomputable def measuredPhasor (I0 τ ω : ℝ) : Phasor :=
  mkPhasor (cosInt I0 τ ω / normInt I0 τ) (sinInt I0 τ ω / normInt I0 τ)

/-- The `g` component of the ideal single-exponential phasor, `1/(1+(ωτ)²)`. -/
noncomputable def singleG (τ ω : ℝ) : ℝ := 1 / (1 + (ω * τ) ^ 2)

/-- The `s` component of the ideal single-exponential phasor, `ωτ/(1+(ωτ)²)`. -/
noncomputable def singleS (τ ω : ℝ) : ℝ := (ω * τ) / (1 + (ω * τ) ^ 2)

/-- The ideal single-exponential phasor point. -/
noncomputable def singlePhasor (τ ω : ℝ) : Phasor := mkPhasor (singleG τ ω) (singleS τ ω)

/-- Finite nonnegative mixture (center of mass) of phasor points.  When the
    weights sum to one this is exactly the convex combination used by the card. -/
noncomputable def mixturePhasor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) : Phasor :=
  Finset.univ.centerMass w p

/-- Kernel convention for the dimensionless phasor, including the explicit
    requirement that instrument response and background are removed. -/
def fluorescenceConvention : ChemLean.Kernel.QuantityConvention := {
  symbol := "P = (g, s)"
  unit := "dimensionless"
  reference := "ideal single-exponential decay after instrument-response and background removal"
}

end PHASOR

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

/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Statements module: the card's assertions as machine-checked theorems.

  Mapping to the theory card:
  * single-exponential phasor formulas `g = 1/(1+(ωτ)²)`,
    `s = ωτ/(1+(ωτ)²)`       → `single_exponential_phasor_on_semicircle`
  * universal semicircle      → `single_exponential_phasor_on_semicircle`
  * nonnegative mixture lies in the convex hull of component phasors
                              → `mixture_phasor_mem_convexHull`
  * consequently lies in the same closed disk
                              → `mixture_phasor_mem_disk`,
                                `mixture_of_single_exponentials_mem_disk`

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，陈述模块：理论卡断言作为
  机器可检验定理。

  与理论卡的映射：
  * 单指数相量公式 `g = 1/(1+(ωτ)²)`、`s = ωτ/(1+(ωτ)²)`
                              → `single_exponential_phasor_on_semicircle`
  * 普适半圆                  → `single_exponential_phasor_on_semicircle`
  * 非负混合位于各分量相量的凸包
                              → `mixture_phasor_mem_convexHull`
  * 因而位于同一闭圆盘内      → `mixture_phasor_mem_disk`、
                                `mixture_of_single_exponentials_mem_disk`
-/

open Real Set Filter MeasureTheory
open scoped Topology

namespace PHASOR

theorem single_exponential_phasor_eq (I0 τ ω : ℝ) (hI0 : 0 < I0) (hτ : 0 < τ) :
    measuredPhasor I0 τ ω = singlePhasor τ ω := by
  have hg : cosInt I0 τ ω / normInt I0 τ = singleG τ ω := by
    rw [cosInt_formula I0 τ ω hτ, decay_integral I0 τ hτ]
    unfold singleG
    field_simp [hI0.ne', hτ.ne']
  have hs : sinInt I0 τ ω / normInt I0 τ = singleS τ ω := by
    rw [sinInt_formula I0 τ ω hτ, decay_integral I0 τ hτ]
    unfold singleS
    field_simp [hI0.ne', hτ.ne']
  unfold measuredPhasor singlePhasor mkPhasor
  rw [hg, hs]

theorem single_exponential_phasor_on_semicircle (I0 τ ω : ℝ)
    (hI0 : 0 < I0) (hτ : 0 < τ) (hω : 0 ≤ ω) :
    phasorG (measuredPhasor I0 τ ω) = singleG τ ω ∧
      phasorS (measuredPhasor I0 τ ω) = singleS τ ω ∧
      (phasorG (measuredPhasor I0 τ ω) - 1 / 2) ^ 2 +
          (phasorS (measuredPhasor I0 τ ω)) ^ 2 = 1 / 4 ∧
      0 < phasorG (measuredPhasor I0 τ ω) ∧
      phasorG (measuredPhasor I0 τ ω) ≤ 1 ∧
      0 ≤ phasorS (measuredPhasor I0 τ ω) := by
  have hEq := single_exponential_phasor_eq I0 τ ω hI0 hτ
  have hG : phasorG (singlePhasor τ ω) = singleG τ ω := by
    simp [phasorG, singlePhasor, mkPhasor]
  have hS : phasorS (singlePhasor τ ω) = singleS τ ω := by
    simp [phasorS, singlePhasor, mkPhasor]
  rw [hEq]
  refine ⟨hG, hS, ?_, ?_, ?_, ?_⟩
  · rw [hG, hS]
    exact (singlePhasor_semicircle τ ω hτ hω).1
  · rw [hG]
    exact (singlePhasor_semicircle τ ω hτ hω).2.1
  · rw [hG]
    exact (singlePhasor_semicircle τ ω hτ hω).2.2.1
  · rw [hS]
    exact (singlePhasor_semicircle τ ω hτ hω).2.2.2

theorem mixture_phasor_mem_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) :
    mixturePhasor w p ∈ convexHull ℝ (Set.range p) := by
  unfold mixturePhasor
  exact Finset.centerMass_mem_convexHull (Finset.univ : Finset ι)
    (fun i _ => hw i) (by rw [hsum]; norm_num)
    (fun i _ => Set.mem_range_self i)

theorem mixture_phasor_mem_disk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) (hdisk : ∀ i, p i ∈ phasorDisk) :
    mixturePhasor w p ∈ phasorDisk := by
  unfold mixturePhasor
  exact (convex_closedBall semicircleCenter (1 / 2)).centerMass_mem
    (fun i _ => hw i) (by rw [hsum]; norm_num) (fun i _ => hdisk i)

theorem mixture_of_single_exponentials_mem_convexHull {ι : Type*}
    [Fintype ι] [DecidableEq ι] (w τ ω : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) :
    mixturePhasor w (fun i => singlePhasor (τ i) (ω i)) ∈
      convexHull ℝ (Set.range fun i => singlePhasor (τ i) (ω i)) :=
  mixture_phasor_mem_convexHull w (fun i => singlePhasor (τ i) (ω i)) hw hsum

theorem mixture_of_single_exponentials_mem_disk {ι : Type*}
    [Fintype ι] [DecidableEq ι] (w τ ω : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) (hτ : ∀ i, 0 < τ i) (hω : ∀ i, 0 ≤ ω i) :
    mixturePhasor w (fun i => singlePhasor (τ i) (ω i)) ∈ phasorDisk := by
  apply mixture_phasor_mem_disk w (fun i => singlePhasor (τ i) (ω i)) hw hsum
  intro i
  exact singlePhasor_mem_disk (τ i) (ω i) (hτ i) (hω i)

theorem nontriviality_unit_phasor_values :
    measuredPhasor 1 1 1 = singlePhasor 1 1 ∧
      phasorG (singlePhasor 1 1) = 1 / 2 ∧
      phasorS (singlePhasor 1 1) = 1 / 2 := by
  have h := single_exponential_phasor_eq 1 1 1 (by norm_num) (by norm_num)
  refine ⟨h, ?_, ?_⟩ <;>
    simp [phasorG, phasorS, singlePhasor, singleG, singleS, mkPhasor] <;> norm_num

theorem nontriviality_two_point_mixture :
    mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
        ![singlePhasor 1 0, singlePhasor 1 1] = mkPhasor (3 / 4) (1 / 4) ∧
      (3 / 4 - 1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 < 1 / 4 := by
  constructor
  · unfold mixturePhasor singlePhasor singleG singleS mkPhasor
    simp [Finset.centerMass, Fin.sum_univ_two]
    ext i
    fin_cases i <;> simp <;> norm_num
  · norm_num

end PHASOR
