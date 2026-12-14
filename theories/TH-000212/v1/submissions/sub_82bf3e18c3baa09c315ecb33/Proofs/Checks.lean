/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Concrete instantiations and non-vacuity checks.

  【中文】本模块给出非平凡性/非空性检查：
  * `q=0` 时强度比为 $1$（Bragg 前向不衰减）；
  * 标准 Gaussian 位移（$U=\mathbf 1$）在 $\mathbf q\ne0$ 时强度因子严格小于 $1$，
    即衰减是真实的、不是恒等式退化；
  * 用 `stdGaussian`（`multivariateGaussian 0 1`）给出主定理的一个具体实例，
    说明主定理的假设可满足。

  [English] This module provides non-vacuity / non-triviality checks:
  * at $q=0$ the intensity ratio is $1$ (no attenuation in the forward Bragg direction);
  * for the standard Gaussian displacement ($U=\mathbf 1$) the intensity factor is strictly
    below $1$ whenever $\mathbf q\ne0$, so the attenuation is genuine rather than a degenerate
    identity;
  * a concrete instance of the primary theorem on `stdGaussian`
    (`multivariateGaussian 0 1`), showing its hypotheses are satisfiable.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Proofs.Isotropic

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/-- 【中文】零散射矢量的二次型为零。
[English] The quadratic form vanishes at the zero scattering vector. -/
theorem quadForm_zero (U : Matrix (Fin n) (Fin n) ℝ) : quadForm U 0 = 0 := by
  simp [quadForm]

/-- 【中文】$\mathbf q=0$ 时强度衰减因子为 $1$：前向衍射不被衰减。
[English] At $\mathbf q=0$ the intensity attenuation factor is $1$: forward diffraction is not
attenuated. -/
theorem intensityFactor_zero (U : Matrix (Fin n) (Fin n) ℝ) : intensityFactor U 0 = 1 := by
  rw [intensityFactor, quadForm_zero, neg_zero, Real.exp_zero]

/-- 【中文】$\mathbf q=0$ 时相干强度比为 $1$（$F_0(0)\ne0$）。
[English] At $\mathbf q=0$ the coherent intensity ratio is $1$ (for $F_0(0)\ne0$). -/
theorem coherentIntensityRatio_zero (F₀ : ScatteringVector n → ℂ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) (hF₀ : F₀ 0 ≠ 0) :
    coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) 0 = 1 := by
  rw [coherentIntensityRatio_eq_intensityFactor F₀ hU hF₀, intensityFactor_zero]

/-- 【中文】单位协方差矩阵在 $\mathbf q\ne0$ 处的二次型严格为正：
$\mathbf q^{T}\mathbf 1\mathbf q=\|\mathbf q\|^2>0$。
[English] The quadratic form of the identity covariance matrix is strictly positive for
$\mathbf q\ne0$: $\mathbf q^{T}\mathbf 1\mathbf q=\|\mathbf q\|^2>0$. -/
theorem quadForm_one_pos {q : ScatteringVector n} (hq : q ≠ 0) :
    0 < quadForm (1 : Matrix (Fin n) (Fin n) ℝ) q := by
  rw [quadForm_one, pow_two]
  exact mul_self_pos.mpr (norm_ne_zero_iff.mpr hq)

/-- 【中文】单位协方差的强度因子：$e^{-\|\mathbf q\|^2}$。
[English] Intensity factor for the identity covariance: $e^{-\|\mathbf q\|^2}$. -/
theorem intensityFactor_one (q : ScatteringVector n) :
    intensityFactor (1 : Matrix (Fin n) (Fin n) ℝ) q = Real.exp (-(‖q‖ ^ 2)) := by
  rw [intensityFactor, quadForm_one]

/-- 【中文】非平凡性检查：$\mathbf q\ne0$ 时单位协方差的强度因子严格小于 $1$，
衰减真的发生。
[English] Non-triviality check: for $\mathbf q\ne0$ the intensity factor of the identity
covariance is strictly less than $1$, so attenuation really occurs. -/
theorem attenuation_strict_one {q : ScatteringVector n} (hq : q ≠ 0) :
    intensityFactor (1 : Matrix (Fin n) (Fin n) ℝ) q < 1 :=
  intensityFactor_lt_one (quadForm_one_pos hq)

/-- 【中文】标准 Gaussian 位移（$U=\mathbf 1$）的特征函数为
$e^{-\|\mathbf q\|^2/2}$。
[English] The characteristic function of the standard Gaussian displacement ($U=\mathbf 1$) is
$e^{-\|\mathbf q\|^2/2}$. -/
theorem stdGaussian_charFun (q : ScatteringVector n) :
    charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) q = Complex.exp (-(‖q‖ ^ 2) / 2) := by
  rw [charFun_stdGaussian]

/-- 【中文】具体实例：标准 Gaussian 位移下相干强度比为
$e^{-\|\mathbf q\|^2}$，主定理的假设可满足。
[English] Concrete instance: for the standard Gaussian displacement the coherent intensity
ratio is $e^{-\|\mathbf q\|^2}$, so the primary theorem's hypotheses are satisfiable. -/
theorem stdGaussian_coherentIntensityRatio (F₀ : ScatteringVector n → ℂ)
    {q : ScatteringVector n} (hF₀ : F₀ q ≠ 0) :
    coherentIntensityRatio F₀ (stdGaussian (EuclideanSpace ℝ (Fin n))) q =
      Real.exp (-(‖q‖ ^ 2)) := by
  rw [← multivariateGaussian_zero_one,
    coherentIntensityRatio_eq_intensityFactor F₀ Matrix.PosSemidef.one hF₀,
    intensityFactor_one]

end

end ChemLean.DWF
