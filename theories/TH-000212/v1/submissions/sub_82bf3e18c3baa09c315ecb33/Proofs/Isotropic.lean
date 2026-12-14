/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Isotropic displacement and unit conventions.

  【中文】本模块处理理论卡的各向同性分支：若 $U=s\,\mathbf 1$，则
  $$\langle(\mathbf q\cdot\mathbf u)^2\rangle
    =\|\mathbf q\|^2\langle u_\parallel^2\rangle
    =s\|\mathbf q\|^2,$$
  振幅因子为 $e^{-s\|\mathbf q\|^2/2}$，强度因子为 $e^{-s\|\mathbf q\|^2}$。
  同时把以 $\mathrm{cm^{-1}}$ 输入的散射矢量按 kernel 单位约定换算到
  $\mathrm{m^{-1}}$，并给出相应的指数标度。

  [English] This module handles the isotropic branch of the card: if $U=s\,\mathbf 1$, then
  $$\langle(\mathbf q\cdot\mathbf u)^2\rangle
    =\|\mathbf q\|^2\langle u_\parallel^2\rangle
    =s\|\mathbf q\|^2,$$
  the amplitude factor is $e^{-s\|\mathbf q\|^2/2}$ and the intensity factor is
  $e^{-s\|\mathbf q\|^2}$. It also converts a scattering vector given in $\mathrm{cm^{-1}}$ to
  $\mathrm{m^{-1}}$ according to the kernel unit convention, and records the resulting
  exponential scaling.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Proofs.Intensity

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ## Isotropic displacement: $U=s\,\mathbf 1$ -/

/-- 【中文】各向同性情形下 $\langle(\mathbf q\cdot\mathbf u)^2\rangle
=\|\mathbf q\|^2\langle u_\parallel^2\rangle$，即
$\mathbf q^{T}U\mathbf q=q^2\langle u_\parallel^2\rangle$。

[English] In the isotropic case
$\langle(\mathbf q\cdot\mathbf u)^2\rangle
=\|\mathbf q\|^2\langle u_\parallel^2\rangle$, i.e.
$\mathbf q^{T}U\mathbf q=q^2\langle u_\parallel^2\rangle$. -/
theorem secondMoment_eq_norm_sq_mul_parallelVariance {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) {q : ScatteringVector n} (hq : q ≠ 0) :
    ∫ u, (⟪q, u⟫ : ℝ) ^ 2 ∂(multivariateGaussian (0 : ScatteringVector n) U) =
      ‖q‖ ^ 2 * parallelVariance U q := by
  rw [secondMoment_eq_quadForm hU q, quadForm_eq_norm_sq_mul_parallelVariance U hq]

/-- 【中文】各向同性振幅因子：$e^{-s\|\mathbf q\|^2/2}$。
[English] Isotropic amplitude factor: $e^{-s\|\mathbf q\|^2/2}$. -/
theorem amplitudeFactor_isotropic (s : ℝ) (q : ScatteringVector n) :
    amplitudeFactor (isotropicCovariance n s) q = Complex.exp (-(s * ‖q‖ ^ 2) / 2) := by
  rw [amplitudeFactor, quadForm_isotropic]
  congr 1
  push_cast
  ring

/-- 【中文】各向同性强度因子：$e^{-s\|\mathbf q\|^2}$。
[English] Isotropic intensity factor: $e^{-s\|\mathbf q\|^2}$. -/
theorem intensityFactor_isotropic (s : ℝ) (q : ScatteringVector n) :
    intensityFactor (isotropicCovariance n s) q = Real.exp (-(s * ‖q‖ ^ 2)) := by
  rw [intensityFactor, quadForm_isotropic]

/-- 【中文】各向同性强度因子用 $\langle u_\parallel^2\rangle$ 表示：
$e^{-\|\mathbf q\|^2\langle u_\parallel^2\rangle}$（$\mathbf q\ne0$）。

[English] Isotropic intensity factor in terms of $\langle u_\parallel^2\rangle$:
$e^{-\|\mathbf q\|^2\langle u_\parallel^2\rangle}$ (for $\mathbf q\ne0$). -/
theorem intensityFactor_isotropic_parallel (s : ℝ) {q : ScatteringVector n} (hq : q ≠ 0) :
    intensityFactor (isotropicCovariance n s) q =
      Real.exp (-(‖q‖ ^ 2 * parallelVariance (isotropicCovariance n s) q)) := by
  rw [intensityFactor, quadForm_eq_norm_sq_mul_parallelVariance _ hq]

/-- 【中文】各向同性强度因子化简：
$\langle u_\parallel^2\rangle=s$ 给出 $e^{-\|\mathbf q\|^2 s}$（$\mathbf q\ne0$）。

[English] Isotropic intensity-factor simplification:
$\langle u_\parallel^2\rangle=s$ gives $e^{-\|\mathbf q\|^2 s}$ (for $\mathbf q\ne0$). -/
theorem intensityFactor_isotropic_parallel_eq (s : ℝ) {q : ScatteringVector n} (hq : q ≠ 0) :
    intensityFactor (isotropicCovariance n s) q = Real.exp (-(‖q‖ ^ 2 * s)) := by
  rw [intensityFactor_isotropic_parallel s hq, parallelVariance_isotropic s hq]

/-- 【中文】结构因子与位移独立时，各向同性相干强度比
$|\langle F\rangle/F_0|^2=e^{-\|\mathbf q\|^2 s}$（$F_0(\mathbf q)\ne0$）。

[English] With independent displacements, the isotropic coherent intensity ratio is
$|\langle F\rangle/F_0|^2=e^{-\|\mathbf q\|^2 s}$ (for $F_0(\mathbf q)\ne0$). -/
theorem coherentIntensityRatio_isotropic (F₀ : ScatteringVector n → ℂ) {s : ℝ}
    (hs : 0 ≤ s) {q : ScatteringVector n} (hF₀ : F₀ q ≠ 0) :
    coherentIntensityRatio F₀ (multivariateGaussian (0 : ScatteringVector n)
        (isotropicCovariance n s)) q = Real.exp (-(s * ‖q‖ ^ 2)) := by
  have hPSD : (isotropicCovariance n s).PosSemidef := by
    rw [isotropicCovariance]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hs
  rw [coherentIntensityRatio_eq_intensityFactor F₀ hPSD hF₀, intensityFactor_isotropic]

/-! ## Unit conventions: $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$ -/

/-- 【中文】以 $\mathrm{cm^{-1}}$ 给出的散射矢量换算到相干 SI 单位后，强度因子的指数按
换算因子的平方缩放：
$e^{-(\text{toSI})^2\mathbf q^{T}U\mathbf q}$（$U$ 以 $\mathrm{m^2}$ 计）。

[English] After converting a scattering vector given in $\mathrm{cm^{-1}}$ to coherent SI
units, the intensity-factor exponent scales by the square of the conversion factor:
$e^{-(\text{toSI})^2\mathbf q^{T}U\mathbf q}$ (with $U$ in $\mathrm{m^2}$). -/
theorem intensityFactor_invCmScattering (U : Matrix (Fin n) (Fin n) ℝ)
    (q : ScatteringVector n) :
    intensityFactor U (invCmScattering q) =
      Real.exp (-(ChemLean.Kernel.SIUnit.invCentimeter.toSI ^ 2 * quadForm U q)) := by
  rw [intensityFactor, quadForm_invCmScattering]

/-- 【中文】以 $\mathrm{cm^{-1}}$ 给出的散射矢量换算后，振幅因子的指数同样按
换算因子的平方缩放。
[English] After the $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$ conversion, the amplitude-factor
exponent scales by the square of the conversion factor. -/
theorem amplitudeFactor_invCmScattering (U : Matrix (Fin n) (Fin n) ℝ)
    (q : ScatteringVector n) :
    amplitudeFactor U (invCmScattering q) =
      Complex.exp (-(ChemLean.Kernel.SIUnit.invCentimeter.toSI ^ 2 * quadForm U q) / 2) := by
  rw [amplitudeFactor, quadForm_invCmScattering]
  congr 1
  push_cast
  ring

end

end ChemLean.DWF
