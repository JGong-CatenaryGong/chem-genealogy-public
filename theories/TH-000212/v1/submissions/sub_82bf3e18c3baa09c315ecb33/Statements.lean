/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Statement layer.

  【中文】本模块把理论卡的完整陈述组装成主定理 `ChemLean.DWF.debyeWaller`：
  对零均值 Gaussian 位移（协方差矩阵 $U$，半正定）与可乘静态结构因子，
  * 平均结构振幅分解：$\langle F\rangle=F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$；
  * 特征函数：$\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}
      =e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$；
  * 相干强度比：$I_{\mathrm{coh}}/I_0
      =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$（$F_0\ne0$）；
  * 强度因子满足 $0<e^{-\mathbf q^{T}U\mathbf q}\le1$，且当
    $\mathbf q^{T}U\mathbf q>0$ 时严格小于 $1$。
  另有各向同性分支定理 `ChemLean.DWF.debyeWaller_isotropic`：
  $U=s\,\mathbf 1$ 时 $\langle u_\parallel^2\rangle=s$，
  振幅因子 $e^{-s\|\mathbf q\|^2/2}$、强度因子 $e^{-s\|\mathbf q\|^2}$。
  这些结论都只是"衰减强度、不改变 Bragg 条件（峰位由 $F_0(\mathbf q)$ 决定）"的形式化；
  卡片明确排除非谐/非 Gaussian 无序、非弹性与漫散射、Williamson–Hall 峰宽模型。

  [English] This module assembles the complete card statement into the primary theorem
  `ChemLean.DWF.debyeWaller`: for a zero-mean Gaussian displacement (covariance matrix $U$,
  positive semidefinite) and a multiplicative static structure factor,
  * mean structure amplitude factorization:
    $\langle F\rangle=F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$;
  * characteristic function: $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}
      =e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$;
  * coherent intensity ratio: $I_{\mathrm{coh}}/I_0
      =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$ (for $F_0\ne0$);
  * the intensity factor satisfies $0<e^{-\mathbf q^{T}U\mathbf q}\le1$, and is strictly below
    $1$ whenever $\mathbf q^{T}U\mathbf q>0$.
  The isotropic branch is `ChemLean.DWF.debyeWaller_isotropic`: for $U=s\,\mathbf 1$,
  $\langle u_\parallel^2\rangle=s$, the amplitude factor is $e^{-s\|\mathbf q\|^2/2}$ and the
  intensity factor is $e^{-s\|\mathbf q\|^2}$. All of these formalize only "attenuate the
  intensity without changing the Bragg condition (peak positions are fixed by
  $F_0(\mathbf q)$)"; the card explicitly excludes anharmonic / non-Gaussian disorder,
  inelastic and diffuse scattering, and peak-broadening models such as Williamson–Hall.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Proofs

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/-- 【中文】**主定理（Debye–Waller 热衍射衰减）**。设原子位移
$\mathbf u$ 服从零均值 Gaussian 分布、协方差矩阵为半正定的 $U$，
$F_0(\mathbf q)\ne0$，且结构振幅可乘分解
$F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$。则
1. 平均结构振幅分解为 $\langle F\rangle
   =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$；
2. 特征函数 $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
   =e^{-\mathbf q^{T}U\mathbf q/2}$；
3. 相干强度比 $I_{\mathrm{coh}}/I_0
   =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$；
4. $e^{-\mathbf q^{T}U\mathbf q}$
   $=e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$；
5. 强度因子严格为正且不超过 $1$；
6. 当 $\mathbf q^{T}U\mathbf q>0$ 时强度因子严格小于 $1$。

[English] **Primary theorem (Debye–Waller thermal diffraction attenuation)**. Let the atomic
displacement $\mathbf u$ follow a zero-mean Gaussian law with positive semidefinite covariance
matrix $U$, let $F_0(\mathbf q)\ne0$, and assume the multiplicative structure-amplitude
decomposition $F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$. Then
1. the mean structure amplitude factorizes as $\langle F\rangle
   =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$;
2. the characteristic function is $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
   =e^{-\mathbf q^{T}U\mathbf q/2}$;
3. the coherent intensity ratio is $I_{\mathrm{coh}}/I_0
   =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$;
4. $e^{-\mathbf q^{T}U\mathbf q}
   =e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle}$;
5. the intensity factor is strictly positive and at most $1$;
6. the intensity factor is strictly below $1$ whenever $\mathbf q^{T}U\mathbf q>0$. -/
theorem debyeWaller (F₀ : ScatteringVector n → ℂ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) {q : ScatteringVector n} (hF₀ : F₀ q ≠ 0) :
    (meanAmplitude F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
        F₀ q * amplitudeFactor U q) ∧
    (charFun (multivariateGaussian (0 : ScatteringVector n) U) q =
        amplitudeFactor U q) ∧
    (coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n) U) q =
        intensityFactor U q) ∧
    (intensityFactor U q =
        Real.exp (-(∫ u, (⟪q, u⟫ : ℝ) ^ 2
          ∂(multivariateGaussian (0 : ScatteringVector n) U)))) ∧
    (0 < intensityFactor U q ∧ intensityFactor U q ≤ 1) ∧
    (0 < quadForm U q → intensityFactor U q < 1) := by
  refine ⟨meanAmplitude_multivariateGaussian F₀ hU q,
    charFun_multivariateGaussian_zero hU q,
    coherentIntensityRatio_eq_intensityFactor F₀ hU hF₀,
    intensityFactor_eq_exp_neg_secondMoment hU q,
    ⟨intensityFactor_pos U q, intensityFactor_le_one hU q⟩, ?_⟩
  exact intensityFactor_lt_one

/-- 【中文】**各向同性分支**。设 $U=s\,\mathbf 1$（$s\ge0$）、$\mathbf q\ne0$、
$F_0(\mathbf q)\ne0$。则
1. 振幅因子为 $e^{-s\|\mathbf q\|^2/2}$；
2. 强度因子为 $e^{-s\|\mathbf q\|^2}$；
3. 二阶矩分解为 $\langle(\mathbf q\cdot\mathbf u)^2\rangle
   =\|\mathbf q\|^2\langle u_\parallel^2\rangle$；
4. 沿 $\mathbf q$ 的位移方差为 $\langle u_\parallel^2\rangle=s$；
5. 相干强度比为 $e^{-s\|\mathbf q\|^2}$。

[English] **Isotropic branch**. Let $U=s\,\mathbf 1$ with $s\ge0$, $\mathbf q\ne0$, and
$F_0(\mathbf q)\ne0$. Then
1. the amplitude factor is $e^{-s\|\mathbf q\|^2/2}$;
2. the intensity factor is $e^{-s\|\mathbf q\|^2}$;
3. the second moment factorizes as $\langle(\mathbf q\cdot\mathbf u)^2\rangle
   =\|\mathbf q\|^2\langle u_\parallel^2\rangle$;
4. the displacement variance along $\mathbf q$ is $\langle u_\parallel^2\rangle=s$;
5. the coherent intensity ratio is $e^{-s\|\mathbf q\|^2}$. -/
theorem debyeWaller_isotropic (F₀ : ScatteringVector n → ℂ) {s : ℝ} (hs : 0 ≤ s)
    {q : ScatteringVector n} (hq : q ≠ 0) (hF₀ : F₀ q ≠ 0) :
    (amplitudeFactor (isotropicCovariance n s) q = Complex.exp (-(s * ‖q‖ ^ 2) / 2)) ∧
    (intensityFactor (isotropicCovariance n s) q = Real.exp (-(s * ‖q‖ ^ 2))) ∧
    ((∫ u, (⟪q, u⟫ : ℝ) ^ 2
        ∂(multivariateGaussian (0 : ScatteringVector n) (isotropicCovariance n s))) =
      ‖q‖ ^ 2 * parallelVariance (isotropicCovariance n s) q) ∧
    (parallelVariance (isotropicCovariance n s) q = s) ∧
    (coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n)
        (isotropicCovariance n s)) q = Real.exp (-(s * ‖q‖ ^ 2))) := by
  have hPSD : (isotropicCovariance n s).PosSemidef := by
    rw [isotropicCovariance]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hs
  exact ⟨amplitudeFactor_isotropic s q,
    intensityFactor_isotropic s q,
    secondMoment_eq_norm_sq_mul_parallelVariance hPSD hq,
    parallelVariance_isotropic s hq,
    coherentIntensityRatio_isotropic F₀ hs hF₀⟩

/-- 【中文】**单位约定定理**：把以 $\mathrm{cm^{-1}}$ 输入的散射矢量换算为相干 SI 单位
$\mathrm{m^{-1}}$ 后，强度因子的指数乘以换算因子的平方
（$U$ 以 $\mathrm{m^2}$ 计）。

[English] **Unit-convention theorem**: after converting a scattering vector given in
$\mathrm{cm^{-1}}$ into coherent SI units $\mathrm{m^{-1}}$, the intensity-factor exponent is
multiplied by the square of the conversion factor (with $U$ in $\mathrm{m^2}$). -/
theorem debyeWaller_invCm (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) :
    intensityFactor U (invCmScattering q) =
      Real.exp (-(ChemLean.Kernel.SIUnit.invCentimeter.toSI ^ 2 * quadForm U q)) :=
  intensityFactor_invCmScattering U q

end

end ChemLean.DWF
