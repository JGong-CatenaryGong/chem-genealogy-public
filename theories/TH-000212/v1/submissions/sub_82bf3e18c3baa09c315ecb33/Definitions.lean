/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Definitions module.

  【中文】本模块只引入理论卡明确点名的对象：
  * `ScatteringVector`：倒易散射矢量 $\mathbf q$（以 $\mathrm{m^{-1}}$ 计，Lean 中取相干 SI
    数值），指定位移矢量所在的同一有限维实内积空间 `EuclideanSpace ℝ (Fin n)`；
  * `quadForm`：协方差矩阵的二次型 $\mathbf q^{T}U\mathbf q$（单位 $\mathrm{m^2\cdot m^{-2}}$，
    即无量纲，作为 $\langle(\mathbf q\cdot\mathbf u)^2\rangle$ 的代数表达）；
  * `amplitudeFactor`：高斯特征函数给出的振幅衰减因子 $e^{-\mathbf q^{T}U\mathbf q/2}$；
  * `intensityFactor`：相干强度衰减因子 $e^{-\mathbf q^{T}U\mathbf q}$；
  * `meanAmplitude`：平均结构振幅 $\langle F(\mathbf q,\mathbf u)\rangle$，其中
    $F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$（可乘静态结构因子模型）；
  * `coherentIntensityRatio`：相干强度比 $|\langle F\rangle/F_0|^2$；
  * `isotropicCovariance`：各向同性协方差矩阵 $U=s\,\mathbf 1$；
  * `parallelVariance`：沿 $\mathbf q$ 方向的位移方差 $\langle u_\parallel^2\rangle$；
  * `invCmScattering`：把以 $\mathrm{cm^{-1}}$ 给出的散射矢量换算为相干 SI 单位
    $\mathrm{m^{-1}}$（复用 kernel 的 `SIUnit.invCentimeter`）。

  [English] This module introduces exactly the objects named by the theory card:
  * `ScatteringVector`: the reciprocal scattering vector $\mathbf q$ (in $\mathrm{m^{-1}}$;
    represented by its coherent-SI numerical value in Lean), in the same finite-dimensional
    real inner-product space `EuclideanSpace ℝ (Fin n)` as the displacement;
  * `quadForm`: the covariance quadratic form $\mathbf q^{T}U\mathbf q$ (dimensionless,
    serving as the algebraic form of $\langle(\mathbf q\cdot\mathbf u)^2\rangle$);
  * `amplitudeFactor`: the Gaussian characteristic-function amplitude attenuation
    $e^{-\mathbf q^{T}U\mathbf q/2}$;
  * `intensityFactor`: the coherent intensity attenuation $e^{-\mathbf q^{T}U\mathbf q}$;
  * `meanAmplitude`: the mean structure amplitude $\langle F(\mathbf q,\mathbf u)\rangle$ with
    $F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$ (multiplicative static
    structure-factor model);
  * `coherentIntensityRatio`: the coherent intensity ratio $|\langle F\rangle/F_0|^2$;
  * `isotropicCovariance`: the isotropic covariance matrix $U=s\,\mathbf 1$;
  * `parallelVariance`: the displacement variance along $\mathbf q$, $\langle u_\parallel^2\rangle$;
  * `invCmScattering`: conversion of a scattering vector given in $\mathrm{cm^{-1}}$ into
    coherent SI units $\mathrm{m^{-1}}$ (reusing the kernel `SIUnit.invCentimeter`).

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import ChemLean.Kernel.Units
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace ChemLean.DWF

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

/-- 【中文】散射矢量与位移矢量所在的有限维实内积空间
$\mathbb R^n$（$n$ 为空间维数；晶体学中通常 $n=3$）。
[English] The finite-dimensional real inner-product space $\mathbb R^n$ hosting both the
scattering vector and the displacement vector ($n$ is the spatial dimension, usually $n=3$
in crystallography). -/
abbrev ScatteringVector (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- 【中文】协方差矩阵 $U$ 的二次型
$\mathbf q^{T}U\mathbf q=\sum_{i,j}q_iU_{ij}q_j$。
在零均值模型下它等于 $\langle(\mathbf q\cdot\mathbf u)^2\rangle$（见
`ChemLean.DWF.secondMoment_eq_quadForm`）。
[English] The quadratic form of the covariance matrix $U$,
$\mathbf q^{T}U\mathbf q=\sum_{i,j}q_iU_{ij}q_j$. In the zero-mean model it equals
$\langle(\mathbf q\cdot\mathbf u)^2\rangle$ (see `ChemLean.DWF.secondMoment_eq_quadForm`). -/
def quadForm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) : ℝ :=
  q ⬝ᵥ (U *ᵥ q)

/-- 【中文】高斯特征函数给出的相干振幅衰减因子
$\langle e^{i\mathbf q\cdot\mathbf u}\rangle=e^{-\mathbf q^{T}U\mathbf q/2}$
（作为复数）。
[English] The coherent amplitude attenuation factor produced by the Gaussian characteristic
function, $\langle e^{i\mathbf q\cdot\mathbf u}\rangle=e^{-\mathbf q^{T}U\mathbf q/2}$
(as a complex number). -/
def amplitudeFactor {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) : ℂ :=
  Complex.exp (-(quadForm U q) / 2)

/-- 【中文】相干强度衰减因子
$I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)=e^{-\mathbf q^{T}U\mathbf q}$。
[English] The coherent intensity attenuation factor
$I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)=e^{-\mathbf q^{T}U\mathbf q}$. -/
def intensityFactor {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) : ℝ :=
  Real.exp (-(quadForm U q))

/-- 【中文】可乘静态结构因子模型下的平均结构振幅
$\langle F(\mathbf q,\mathbf u)\rangle
 =\int F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}\,\mathrm d\mu(\mathbf u)$，
其中 $\mu$ 是位移 $\mathbf u$ 的分布。
[English] The mean structure amplitude in the multiplicative static structure-factor model,
$\langle F(\mathbf q,\mathbf u)\rangle
 =\int F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}\,\mathrm d\mu(\mathbf u)$,
where $\mu$ is the law of the displacement $\mathbf u$. -/
def meanAmplitude {n : ℕ} (F₀ : ScatteringVector n → ℂ)
    (μ : Measure (ScatteringVector n)) (q : ScatteringVector n) : ℂ :=
  ∫ u, F₀ q * Complex.exp (Complex.I * ⟪q, u⟫) ∂μ

/-- 【中文】相干强度比 $I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)
=|\langle F\rangle/F_0|^2$（对 $F_0(\mathbf q)\ne0$）。
[English] The coherent intensity ratio
$I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)=|\langle F\rangle/F_0|^2$
(for $F_0(\mathbf q)\ne0$). -/
def coherentIntensityRatio {n : ℕ} (F₀ : ScatteringVector n → ℂ)
    (μ : Measure (ScatteringVector n)) (q : ScatteringVector n) : ℝ :=
  Complex.normSq (meanAmplitude F₀ μ q / F₀ q)

/-- 【中文】无位移参考强度 $I_0(\mathbf q)=|F_0(\mathbf q)|^2$。
[English] The undisplaced reference intensity $I_0(\mathbf q)=|F_0(\mathbf q)|^2$. -/
def staticIntensity {n : ℕ} (F₀ : ScatteringVector n → ℂ) (q : ScatteringVector n) : ℝ :=
  Complex.normSq (F₀ q)

/-- 【中文】相干强度 $I_{\mathrm{coh}}(\mathbf q)=|\langle F(\mathbf q,\mathbf u)\rangle|^2$。
[English] The coherent intensity
$I_{\mathrm{coh}}(\mathbf q)=|\langle F(\mathbf q,\mathbf u)\rangle|^2$. -/
def coherentIntensity {n : ℕ} (F₀ : ScatteringVector n → ℂ)
    (μ : Measure (ScatteringVector n)) (q : ScatteringVector n) : ℝ :=
  Complex.normSq (meanAmplitude F₀ μ q)

/-- 【中文】各向同性协方差矩阵 $U=s\,\mathbf 1$，其中 $s=\langle u_\parallel^2\rangle$
为沿任意方向的位移方差（单位 $\mathrm{m^2}$）。
[English] The isotropic covariance matrix $U=s\,\mathbf 1$, where
$s=\langle u_\parallel^2\rangle$ is the displacement variance along any direction
(in $\mathrm{m^2}$). -/
def isotropicCovariance (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  s • 1

/-- 【中文】沿散射矢量方向的位移方差
$\langle u_\parallel^2\rangle
 =\langle(\hat{\mathbf q}\cdot\mathbf u)^2\rangle
 =\hat{\mathbf q}^{T}U\hat{\mathbf q}$，其中
$\hat{\mathbf q}=\|\mathbf q\|^{-1}\mathbf q$。
[English] The displacement variance along the scattering-vector direction,
$\langle u_\parallel^2\rangle
 =\langle(\hat{\mathbf q}\cdot\mathbf u)^2\rangle
 =\hat{\mathbf q}^{T}U\hat{\mathbf q}$ with
$\hat{\mathbf q}=\|\mathbf q\|^{-1}\mathbf q$. -/
def parallelVariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (q : ScatteringVector n) : ℝ :=
  quadForm U (‖q‖⁻¹ • q)

/-- 【中文】把以 $\mathrm{cm^{-1}}$ 给出的散射矢量数值换算为相干 SI 单位
$\mathrm{m^{-1}}$：乘以 kernel 单位 `ChemLean.Kernel.SIUnit.invCentimeter`
的换算因子 `toSI`（$=100$）。
[English] Converts a scattering-vector value given in $\mathrm{cm^{-1}}$ into coherent SI units
$\mathrm{m^{-1}}$ by multiplying with the kernel conversion factor `toSI` of
`ChemLean.Kernel.SIUnit.invCentimeter` ($=100$). -/
def invCmScattering {n : ℕ} (q : ScatteringVector n) : ScatteringVector n :=
  ChemLean.Kernel.SIUnit.invCentimeter.toSI • q

/-! ## Elementary algebraic facts about the quadratic form -/

/-- 【中文】欧氏空间中向量与自身的点积等于其范数平方。
[English] The dot product of a Euclidean vector with itself is its squared norm. -/
theorem dotProduct_self {n : ℕ} (q : ScatteringVector n) : q ⬝ᵥ q = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- 【中文】单位矩阵对应的二次型就是范数平方 $\|\mathbf q\|^2$。
[English] The quadratic form of the identity matrix is the squared norm $\|\mathbf q\|^2$. -/
theorem quadForm_one {n : ℕ} (q : ScatteringVector n) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) q = ‖q‖ ^ 2 := by
  rw [quadForm, Matrix.one_mulVec, dotProduct_self]

/-- 【中文】二次型的齐次性：$\mathbf q\mapsto c\mathbf q$ 使
$\mathbf q^{T}U\mathbf q$ 乘以 $c^2$。
[English] Homogeneity of the quadratic form: replacing $\mathbf q$ by $c\mathbf q$ multiplies
$\mathbf q^{T}U\mathbf q$ by $c^2$. -/
theorem quadForm_smul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (q : ScatteringVector n) :
    quadForm U (c • q) = c ^ 2 * quadForm U q := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- 【中文】各向同性协方差矩阵的二次型为 $s\|\mathbf q\|^2$。
[English] The quadratic form of the isotropic covariance matrix is $s\|\mathbf q\|^2$. -/
theorem quadForm_isotropic {n : ℕ} (s : ℝ) (q : ScatteringVector n) :
    quadForm (isotropicCovariance n s) q = s * ‖q‖ ^ 2 := by
  rw [isotropicCovariance, quadForm]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_self]

/-- 【中文】单位方向上的位移：$\|\,\|\mathbf q\|^{-1}\mathbf q\|=1$（$\mathbf q\ne0$）。
[English] The unit direction vector satisfies
$\|\,\|\mathbf q\|^{-1}\mathbf q\|=1$ (for $\mathbf q\ne0$). -/
theorem norm_inv_smul_self {n : ℕ} {q : ScatteringVector n} (hq : q ≠ 0) :
    ‖(‖q‖⁻¹ : ℝ) • q‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

/-- 【中文】各向同性情形下沿 $\mathbf q$ 的位移方差就是 $s$。
[English] In the isotropic case the displacement variance along $\mathbf q$ is just $s$. -/
theorem parallelVariance_isotropic {n : ℕ} (s : ℝ) {q : ScatteringVector n} (hq : q ≠ 0) :
    parallelVariance (isotropicCovariance n s) q = s := by
  rw [parallelVariance, quadForm_isotropic, norm_inv_smul_self hq]
  ring

/-- 【中文】$\langle(\mathbf q\cdot\mathbf u)^2\rangle$ 的各向同性分解：
$\mathbf q^{T}U\mathbf q=\|\mathbf q\|^2\,\hat{\mathbf q}^{T}U\hat{\mathbf q}
=\|\mathbf q\|^2\langle u_\parallel^2\rangle$（$\mathbf q\ne0$）。
[English] Isotropic decomposition of $\langle(\mathbf q\cdot\mathbf u)^2\rangle$:
$\mathbf q^{T}U\mathbf q=\|\mathbf q\|^2\,\hat{\mathbf q}^{T}U\hat{\mathbf q}
=\|\mathbf q\|^2\langle u_\parallel^2\rangle$ (for $\mathbf q\ne0$). -/
theorem quadForm_eq_norm_sq_mul_parallelVariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {q : ScatteringVector n} (hq : q ≠ 0) :
    quadForm U q = ‖q‖ ^ 2 * parallelVariance U q := by
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hdecomp : q = ‖q‖ • ((‖q‖⁻¹ : ℝ) • q) := by
    rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
  conv_lhs => rw [hdecomp]
  rw [quadForm_smul]
  rfl

/-- 【中文】$\mathrm{cm^{-1}}$ 到 $\mathrm{m^{-1}}$ 的换算因子为正。
[English] The conversion factor from $\mathrm{cm^{-1}}$ to $\mathrm{m^{-1}}$ is positive. -/
theorem invCentimeter_toSI_pos :
    0 < ChemLean.Kernel.SIUnit.invCentimeter.toSI :=
  ChemLean.Kernel.SIUnit.invCentimeter.toSI_pos

/-- 【中文】以 $\mathrm{cm^{-1}}$ 输入时，二次型按换算因子的平方缩放：
$\mathbf q_{\mathrm{cm}}^{T}U\mathbf q_{\mathrm{cm}}$ 对应
$(\text{toSI})^2\,\mathbf q^{T}U\mathbf q$（$U$ 以 $\mathrm{m^2}$ 计）。
[English] With input in $\mathrm{cm^{-1}}$, the quadratic form scales by the square of the
conversion factor: $\mathbf q_{\mathrm{cm}}^{T}U\mathbf q_{\mathrm{cm}}$ corresponds to
$(\text{toSI})^2\,\mathbf q^{T}U\mathbf q$ (with $U$ in $\mathrm{m^2}$). -/
theorem quadForm_invCmScattering {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (q : ScatteringVector n) :
    quadForm U (invCmScattering q) =
      ChemLean.Kernel.SIUnit.invCentimeter.toSI ^ 2 * quadForm U q := by
  rw [invCmScattering, quadForm_smul]

end

end ChemLean.DWF
