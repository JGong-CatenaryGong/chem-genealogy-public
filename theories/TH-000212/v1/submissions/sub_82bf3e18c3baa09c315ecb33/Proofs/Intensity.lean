/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Coherent intensity attenuation.

  【中文】本模块给出理论卡的核心结论：对非零静态结构因子，
  相干强度比等于强度衰减因子
  $I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)
    =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$。
  同时给出"平均振幅 = 静态结构因子 × 振幅衰减因子"的显式形式，
  以及强度因子的正性、上界与二阶矩形式。

  [English] This module establishes the card's core conclusion: for a nonzero static structure
  factor, the coherent intensity ratio equals the intensity attenuation factor
  $I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)
    =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$.
  It also records the explicit form "mean amplitude = static structure factor × amplitude
  attenuation factor", together with positivity, an upper bound, and the second-moment form of
  the intensity factor.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Proofs.Characteristic

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/-- 【中文】零均值 Gaussian 位移下平均结构振幅的显式形式：
$\langle F(\mathbf q,\mathbf u)\rangle
 =F_0(\mathbf q)e^{-\mathbf q^{T}U\mathbf q/2}$。

[English] Explicit mean structure amplitude for a zero-mean Gaussian displacement:
$\langle F(\mathbf q,\mathbf u)\rangle
 =F_0(\mathbf q)e^{-\mathbf q^{T}U\mathbf q/2}$. -/
theorem meanAmplitude_multivariateGaussian (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) (q : ScatteringVector n) :
    meanAmplitude F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
      F₀ q * amplitudeFactor U q := by
  rw [meanAmplitude_eq, charFun_multivariateGaussian_zero hU]

/-- 【中文】**相干强度衰减主恒等式**：当 $F_0(\mathbf q)\ne0$ 时，
$$\frac{I_{\mathrm{coh}}(\mathbf q)}{I_0(\mathbf q)}
  =\left|\frac{\langle F(\mathbf q,\mathbf u)\rangle}{F_0(\mathbf q)}\right|^2
  =e^{-\mathbf q^{T}U\mathbf q}.$$
Bragg 条件（峰位）不受影响，只有相干强度被衰减。

[English] **Primary coherent-intensity attenuation identity**: when $F_0(\mathbf q)\ne0$,
$$\frac{I_{\mathrm{coh}}(\mathbf q)}{I_0(\mathbf q)}
  =\left|\frac{\langle F(\mathbf q,\mathbf u)\rangle}{F_0(\mathbf q)}\right|^2
  =e^{-\mathbf q^{T}U\mathbf q}.$$
The Bragg condition (peak position) is unaffected; only the coherent intensity is attenuated. -/
theorem coherentIntensityRatio_eq_intensityFactor (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) {q : ScatteringVector n}
    (hF₀ : F₀ q ≠ 0) :
    coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
      intensityFactor U q := by
  have hratio : coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q
      = Complex.normSq (amplitudeFactor U q) := by
    rw [coherentIntensityRatio, meanAmplitude_eq, charFun_multivariateGaussian_zero hU]
    rw [mul_div_cancel_left₀ _ hF₀]
  rw [hratio, normSq_amplitudeFactor]

/-- 【中文】**Bragg 条件不变的乘性形式**：相干强度恰为无位移静态强度乘以正衰减因子，
$$I_{\mathrm{coh}}(\mathbf q)=e^{-\mathbf q^{T}U\mathbf q}\,I_0(\mathbf q).$$
衰减只改变强度的标度、不加任何移动峰位的附加项。
[English] **Multiplicative form of “the Bragg condition is unchanged”**: the coherent intensity
is exactly the undisplaced static intensity multiplied by the positive attenuation factor,
$$I_{\mathrm{coh}}(\mathbf q)=e^{-\mathbf q^{T}U\mathbf q}\,I_0(\mathbf q).$$
Attenuation only rescales the intensity and adds no term that would shift peak positions. -/
theorem coherentIntensity_eq_staticIntensity_mul_intensityFactor (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) (q : ScatteringVector n) :
    coherentIntensity F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
      intensityFactor U q * staticIntensity F₀ q := by
  rw [coherentIntensity, staticIntensity, meanAmplitude_multivariateGaussian F₀ hU q,
    Complex.normSq_mul, normSq_amplitudeFactor]
  ring

/-- 【中文】强度衰减因子的二阶矩形式：
$e^{-\mathbf q^{T}U\mathbf q}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$。

[English] Second-moment form of the intensity attenuation factor:
$e^{-\mathbf q^{T}U\mathbf q}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$. -/
theorem coherentIntensityRatio_eq_exp_neg_secondMoment (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) {q : ScatteringVector n}
    (hF₀ : F₀ q ≠ 0) :
    coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
      Real.exp (-(∫ u, (⟪q, u⟫ : ℝ) ^ 2
        ∂(multivariateGaussian (0 : ScatteringVector n) U))) := by
  rw [coherentIntensityRatio_eq_intensityFactor F₀ hU hF₀,
    intensityFactor_eq_exp_neg_secondMoment hU q]

/-! ## Elementary properties of the attenuation factors -/

/-- 【中文】协方差二次型非负（$U$ 半正定）：$\mathbf q^{T}U\mathbf q\ge0$。
[English] The covariance quadratic form is nonnegative for positive semidefinite $U$:
$\mathbf q^{T}U\mathbf q\ge0$. -/
theorem quadForm_nonneg {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (q : ScatteringVector n) : 0 ≤ quadForm U q := by
  have h := hU.dotProduct_mulVec_nonneg q
  simpa [quadForm, star_trivial] using h

/-- 【中文】相干强度衰减因子严格为正。
[English] The coherent intensity attenuation factor is strictly positive. -/
theorem intensityFactor_pos (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) :
    0 < intensityFactor U q :=
  Real.exp_pos _

/-- 【中文】Bragg 条件不变的定量表述：强度比严格为正，衰减不会产生新的零点。
[English] Quantitative form of “the Bragg condition is unchanged”: the intensity ratio is
strictly positive, so attenuation creates no new zeros. -/
theorem coherentIntensityRatio_pos (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) {q : ScatteringVector n}
    (hF₀ : F₀ q ≠ 0) :
    0 < coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q := by
  rw [coherentIntensityRatio_eq_intensityFactor F₀ hU hF₀]
  exact intensityFactor_pos U q

/-- 【中文】Bragg 条件不变（零点形式）：相干强度比恰在 $F_0(\mathbf q)=0$ 处为零；
物理上有意义的是正向陈述——$F_0(\mathbf q)\ne0$ 时强度比严格为正、衰减不产生新零点。
反向方向依赖 Lean 的 $0/0=0$ 除法约定（$F_0=0$ 时强度比在物理上无定义，按约定取 $0$）。
[English] Bragg condition unchanged (zero-set form): the coherent intensity ratio vanishes
exactly where $F_0(\mathbf q)=0$. The physically meaningful direction is the forward one: for
$F_0(\mathbf q)\ne0$ the ratio is strictly positive, so attenuation creates no new zeros. The
reverse direction relies on Lean's $0/0=0$ division convention (for $F_0=0$ the ratio is
physically undefined and is set to $0$ by convention). -/
theorem coherentIntensityRatio_eq_zero_iff (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) (q : ScatteringVector n) :
    coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q = 0 ↔
      F₀ q = 0 := by
  constructor
  · intro hzero
    by_contra hF₀
    have hpos := coherentIntensityRatio_pos F₀ hU hF₀
    linarith
  · intro hF₀
    simp [coherentIntensityRatio, meanAmplitude, hF₀]


/-- 【中文】相干强度衰减因子不超过 $1$：$e^{-\mathbf q^{T}U\mathbf q}\le1$，
即相干强度只会被衰减、不会被放大。
[English] The coherent intensity attenuation factor is at most $1$:
$e^{-\mathbf q^{T}U\mathbf q}\le1$, so coherent intensity is only attenuated, never enhanced. -/
theorem intensityFactor_le_one {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (q : ScatteringVector n) : intensityFactor U q ≤ 1 := by
  rw [intensityFactor, ← Real.exp_zero, Real.exp_le_exp]
  have h := quadForm_nonneg hU q
  linarith

/-- 【中文】若协方差二次型严格为正，则相干强度被严格衰减：
$0<\mathbf q^{T}U\mathbf q\Rightarrow e^{-\mathbf q^{T}U\mathbf q}<1$。
[English] If the covariance quadratic form is strictly positive, the coherent intensity is
strictly attenuated: $0<\mathbf q^{T}U\mathbf q\Rightarrow e^{-\mathbf q^{T}U\mathbf q}<1$. -/
theorem intensityFactor_lt_one {U : Matrix (Fin n) (Fin n) ℝ} {q : ScatteringVector n}
    (hq : 0 < quadForm U q) : intensityFactor U q < 1 := by
  rw [intensityFactor, ← Real.exp_zero, Real.exp_lt_exp]
  linarith

end

end ChemLean.DWF
