/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Gaussian characteristic-function identities.

  【中文】本模块把理论卡中的 Gaussian 位移特征函数恒等式落到 Mathlib 的多元 Gaussian
  测度 `multivariateGaussian 0 U` 上：
  * `charFun_multivariateGaussian_zero`：零均值、协方差矩阵 $U$ 的 Gaussian 位移满足
    $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}$（振幅衰减因子）；
  * `meanAmplitude_eq`：可乘静态结构因子下
    $\langle F(\mathbf q,\mathbf u)\rangle=F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$
    （积分的线性性）；
  * `variance_eq_quadForm`：显式导出协方差
    $\operatorname{Var}[\mathbf q\cdot\mathbf u]=\mathbf q^{T}U\mathbf q$；
  * `secondMoment_eq_quadForm`：零均值给出
    $\langle(\mathbf q\cdot\mathbf u)^2\rangle=\mathbf q^{T}U\mathbf q$；
  * `amplitudeFactor_eq_exp_neg_secondMoment`：把振幅因子写成
    $e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$。

  [English] This module instantiates the card's Gaussian-displacement characteristic-function
  identities on Mathlib's multivariate Gaussian measure `multivariateGaussian 0 U`:
  * `charFun_multivariateGaussian_zero`: for zero mean and covariance matrix $U$,
    $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}$ (the amplitude attenuation factor);
  * `meanAmplitude_eq`: with a multiplicative static structure factor,
    $\langle F(\mathbf q,\mathbf u)\rangle=F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$
    (linearity of the integral);
  * `variance_eq_quadForm`: exports the covariance
    $\operatorname{Var}[\mathbf q\cdot\mathbf u]=\mathbf q^{T}U\mathbf q$;
  * `secondMoment_eq_quadForm`: zero mean gives
    $\langle(\mathbf q\cdot\mathbf u)^2\rangle=\mathbf q^{T}U\mathbf q$;
  * `amplitudeFactor_eq_exp_neg_secondMoment`: rewrites the amplitude factor as
    $e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Definitions

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ## The Gaussian characteristic function -/

/-- 【中文】零均值 Gaussian 位移的特征函数恒等式：
$\langle e^{i\mathbf q\cdot\mathbf u}\rangle
 =e^{-\mathbf q^{T}U\mathbf q/2}$。这里位移分布取
`multivariateGaussian 0 U`，`hU` 是协方差矩阵的半正定性（协方差矩阵必然半正定）。

[English] The characteristic-function identity for a zero-mean Gaussian displacement:
$\langle e^{i\mathbf q\cdot\mathbf u}\rangle
 =e^{-\mathbf q^{T}U\mathbf q/2}$. The displacement law is `multivariateGaussian 0 U`, and
`hU` is positive semidefiniteness of the covariance matrix (automatic for a covariance
matrix). -/
theorem charFun_multivariateGaussian_zero {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (q : ScatteringVector n) :
    charFun (multivariateGaussian (0 : ScatteringVector n) U) q = amplitudeFactor U q := by
  rw [charFun_multivariateGaussian hU]
  simp only [amplitudeFactor, quadForm, inner_zero_right, Complex.ofReal_zero, zero_mul]
  congr 1
  ring

/-- 【中文】可乘静态结构因子下平均结构振幅的分解：
$\langle F(\mathbf q,\mathbf u)\rangle
 =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$。这是 Bochner 积分的线性性，
与位移的具体分布无关。

[English] Factorization of the mean structure amplitude under a multiplicative static
structure factor:
$\langle F(\mathbf q,\mathbf u)\rangle
 =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$. This is linearity of the Bochner
integral and is independent of the displacement law. -/
theorem meanAmplitude_eq (F₀ : ScatteringVector n → ℂ)
    (μ : Measure (ScatteringVector n)) (q : ScatteringVector n) :
    meanAmplitude F₀ μ q = F₀ q * charFun μ q := by
  unfold meanAmplitude charFun
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [real_inner_comm]
  rw [mul_comm Complex.I]

/-! ## Covariance exported from the multivariate Gaussian law -/

/-- 【中文】协方差导出：$\operatorname{Var}[\mathbf q\cdot\mathbf u]
=\mathbf q^{T}U\mathbf q$。该定理说明所用的 Gaussian 测度确实以 $U$ 为协方差矩阵。

[English] Exported covariance: $\operatorname{Var}[\mathbf q\cdot\mathbf u]
=\mathbf q^{T}U\mathbf q$. This theorem shows that the Gaussian law used indeed has covariance
matrix $U$. -/
theorem variance_eq_quadForm {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (q : ScatteringVector n) :
    Var[fun u => ⟪q, u⟫; multivariateGaussian (0 : ScatteringVector n) U] = quadForm U q := by
  rw [← covarianceBilin_self (IsGaussian.memLp_two_id) q,
    covarianceBilin_multivariateGaussian hU q q]
  rfl

/-- 【中文】零均值 Gaussian 位移的二阶矩：
$\langle(\mathbf q\cdot\mathbf u)^2\rangle
 =\operatorname{Var}[\mathbf q\cdot\mathbf u]=\mathbf q^{T}U\mathbf q$。

[English] Second moment of the zero-mean Gaussian displacement:
$\langle(\mathbf q\cdot\mathbf u)^2\rangle
 =\operatorname{Var}[\mathbf q\cdot\mathbf u]=\mathbf q^{T}U\mathbf q$. -/
theorem secondMoment_eq_quadForm {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (q : ScatteringVector n) :
    ∫ u, (⟪q, u⟫ : ℝ) ^ 2 ∂(multivariateGaussian (0 : ScatteringVector n) U) =
      quadForm U q := by
  have hLp : MemLp (fun u : ScatteringVector n => ⟪q, u⟫) 2
      (multivariateGaussian (0 : ScatteringVector n) U) := by
    have h := IsGaussian.memLp_dual (multivariateGaussian (0 : ScatteringVector n) U)
      (innerSL ℝ q) 2 (by simp)
    simpa [innerSL_apply_apply] using h
  have hsub := variance_eq_sub (μ := multivariateGaussian (0 : ScatteringVector n) U) hLp
  have hmean : (multivariateGaussian (0 : ScatteringVector n) U)[fun u => ⟪q, u⟫] = 0 := by
    have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ q)
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : ScatteringVector n) U))
    simp only [id_eq] at hcomp
    rw [integral_id_multivariateGaussian] at hcomp
    simpa [innerSL_apply_apply] using hcomp
  rw [hmean, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hsub
  simp only [Pi.pow_apply] at hsub
  rw [← hsub, variance_eq_quadForm hU q]

/-- 【中文】振幅因子的二阶矩形式：
$e^{-\mathbf q^{T}U\mathbf q/2}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$。

[English] Second-moment form of the amplitude factor:
$e^{-\mathbf q^{T}U\mathbf q/2}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$. -/
theorem amplitudeFactor_eq_exp_neg_secondMoment {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (q : ScatteringVector n) :
    amplitudeFactor U q =
      Complex.exp (-(∫ u, (⟪q, u⟫ : ℝ) ^ 2
        ∂(multivariateGaussian (0 : ScatteringVector n) U)) / 2) := by
  rw [secondMoment_eq_quadForm hU q, amplitudeFactor]

/-- 【中文】强度因子的二阶矩形式：
$e^{-\mathbf q^{T}U\mathbf q}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$。

[English] Second-moment form of the intensity factor:
$e^{-\mathbf q^{T}U\mathbf q}=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$. -/
theorem intensityFactor_eq_exp_neg_secondMoment {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (q : ScatteringVector n) :
    intensityFactor U q =
      Real.exp (-(∫ u, (⟪q, u⟫ : ℝ) ^ 2
        ∂(multivariateGaussian (0 : ScatteringVector n) U))) := by
  rw [secondMoment_eq_quadForm hU q, intensityFactor]

/-- 【中文】振幅因子的模平方等于强度因子：
$|e^{-\mathbf q^{T}U\mathbf q/2}|^2=e^{-\mathbf q^{T}U\mathbf q}$。

[English] The modulus squared of the amplitude factor is the intensity factor:
$|e^{-\mathbf q^{T}U\mathbf q/2}|^2=e^{-\mathbf q^{T}U\mathbf q}$. -/
theorem normSq_exp_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (x : ℂ)) = Real.exp (2 * x) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal, sq, ← Real.exp_add]
  congr 1
  ring

/-- 【中文】振幅因子与强度因子的模平方关系（对协方差矩阵的二次型无额外符号假设）。

[English] The modulus-squared relation between the amplitude and intensity factors (no extra
sign assumption on the covariance quadratic form is needed). -/
theorem normSq_amplitudeFactor {U : Matrix (Fin n) (Fin n) ℝ} (q : ScatteringVector n) :
    Complex.normSq (amplitudeFactor U q) = intensityFactor U q := by
  rw [amplitudeFactor, intensityFactor]
  have harg : (-(quadForm U q) / 2 : ℂ) = ((-(quadForm U q) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, normSq_exp_ofReal]
  congr 1
  ring

end

end ChemLean.DWF
