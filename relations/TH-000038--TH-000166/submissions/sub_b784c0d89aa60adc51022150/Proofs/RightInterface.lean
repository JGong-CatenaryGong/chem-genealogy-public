/-
  ChemRelation — interface copy of the RIGHT endpoint theory.

  Source / 来源:
    theory_no      = TH-000166
    theory_version = 1
    submission_id  = sub_26611ac76dd4a25e93162266
    repo_path      = theories/TH-000166/v1/submissions/sub_26611ac76dd4a25e93162266
    module_root    = ChemLean.Kernel (kernel-1.0.0), toolchain leanprover/lean4:v4.36.0

  This file is a *verbatim copy* of the accepted artifact's `Definitions.lean`,
  `Proofs/Attenuation.lean`, `Proofs/Absorbance.lean` and of the `section Main`
  block of `Statements.lean` (the card-level theorems `beer_lambert_law`,
  `log_form`, `integral_form`, `transmittance_pow`, `beer_lambert`,
  `beer_lambert_of_interface`, `exponential_solution`).  Declaration names and
  signatures are unchanged; only module wiring (this single-file layout) is new,
  as required by the relation-task layout (Proofs/RightInterface.lean).  The
  Chinese/English docstrings are the original ones.

  本文件是已接受工件 `Definitions.lean`、`Proofs/Attenuation.lean`、
  `Proofs/Absorbance.lean` 与 `Statements.lean` 中 `section Main` 的逐字副本，
  仅按关系任务固定布局合并为单文件；声明名与签名未改动。
-/
import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Set MeasureTheory

namespace Beer


/-- 【中文】透射比 $T=P_T/P_0$：透射光功率 $P_T$ 与入射光功率 $P_0$ 之比（无量纲）。

[English] Transmittance $T=P_T/P_0$: the ratio of the transmitted power $P_T$ to the incident
power $P_0$ (dimensionless). -/
noncomputable def transmittance (P₀ P_T : ℝ) : ℝ := P_T / P₀

/-- 【中文】由光强定义的以 10 为底的吸光度
$$A=-\log_{10}T=-\log_{10}(P_T/P_0)=\frac{\ln(P_0/P_T)}{\ln 10},$$
其中 `Real.log` 是自然对数（Mathlib 没有以 10 为底的对数，按换底公式写出）。无量纲。

[English] The decadic absorbance defined from the beam powers,
$$A=-\log_{10}T=-\log_{10}(P_T/P_0)=\frac{\ln(P_0/P_T)}{\ln 10},$$
where `Real.log` is the natural logarithm (Mathlib has no base-10 logarithm, so the change-of-base
formula is written out). Dimensionless. -/
noncomputable def decadicAbsorbance (P₀ P_T : ℝ) : ℝ :=
  -(Real.log (transmittance P₀ P_T)) / Real.log 10

/-- 【中文】指数参考光束 $P(x)=P_0\,e^{-kx}$：衰减定律的解，也用作非空性见证；$x$ 是沿光程的
坐标。功率单位与 $P_0$ 相同。

[English] The exponential reference beam $P(x)=P_0\,e^{-kx}$: the solution of the attenuation law,
also used as the non-emptiness witness; $x$ is the coordinate along the optical path. Its unit of
power is that of $P_0$. -/
noncomputable def expBeam (P₀ k : ℝ) : ℝ → ℝ := fun x => P₀ * Real.exp (-(k) * x)

/-- 【中文】微分衰减定律的严格形式。卡片写作 $dP/P=-\alpha C\,dx$；这里把光功率看成光程坐标
$x$ 的函数 $P$，取衰减系数 $k=\alpha C$，要求 $P$ 在整个光程区间 $[0,b]$ 上可微，且
$$P'(x)=-k\,P(x)\quad(0\le x\le b).$$
单组分时 $k=\alpha\,C$；$n$ 种非相互作用组分时 $k=\sum_i\alpha_iC_i$。

[English] The rigorous form of the differential attenuation law. The card writes
$dP/P=-\alpha C\,dx$; here the power is a function $P$ of the path coordinate $x$, and with
attenuation coefficient $k=\alpha C$ we require that $P$ be differentiable on the whole path
interval $[0,b]$ with
$$P'(x)=-k\,P(x)\qquad(0\le x\le b).$$
For a single component $k=\alpha\,C$; for $n$ noninteracting components $k=\sum_i\alpha_iC_i$. -/
def attenuationLaw (P : ℝ → ℝ) (k b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 b, HasDerivAt P (-(k) * P x) x

/-- 【中文】摩尔吸光系数 $\varepsilon$ 与微分定律比例常数 $\alpha$ 的换算：
卡片同时给出 $\ln(P_0/P_T)=\alpha bC$ 与 $A=\varepsilon bC$，由换底公式得
$\varepsilon=\alpha/\ln 10$。这是约定，不是物理前提。单位与 $\alpha$ 相同。

[English] Conversion between the molar absorptivity $\varepsilon$ and the proportionality constant
$\alpha$ of the differential law: the card states both $\ln(P_0/P_T)=\alpha bC$ and
$A=\varepsilon bC$, so the change-of-base formula gives $\varepsilon=\alpha/\ln 10$. This is a
convention, not a physical premise. Its unit is that of $\alpha$. -/
noncomputable def absorptivity (α : ℝ) : ℝ := α / Real.log 10

/-- 【中文】由比例常数 $\alpha\ge0$ 与光程 $b>0$ 构造共享 kernel 的 `BeerLambertInterface`
（摩尔吸光系数 $\varepsilon=\alpha/\ln 10$，光程 $b$）。`0 ≤ α` 与 `0 < b` 是 kernel 结构字段
`molarAbsorptivity_nonneg`、`pathLength_pos` 所要求的。

[English] The kernel `BeerLambertInterface` built from the proportionality constant $\alpha\ge0$
and the path length $b>0$ (molar absorptivity $\varepsilon=\alpha/\ln 10$, path length $b$).
`0 ≤ α` and `0 < b` are required by the kernel structure fields `molarAbsorptivity_nonneg` and
`pathLength_pos`. -/
noncomputable def interface (α b : ℝ) (hα : 0 ≤ α) (hb : 0 < b) :
    ChemLean.Kernel.BeerLambertInterface where
  molarAbsorptivity := absorptivity α
  pathLength := b
  molarAbsorptivity_nonneg := div_nonneg hα (le_of_lt (Real.log_pos (by norm_num)))
  pathLength_pos := hb

/-- 【中文】独立衰减组分的混合光束：入射功率 $P_0$ 乘以各组分单独存在时的透射比之积，
$$P_{\text{mix}}(x)=P_0\prod_i\frac{P_i(x)}{P_i(0)}.$$
这是“非相互作用”（各组分的衰减互不影响、透射比相乘）的数学形式。

[English] The mixture beam of independently attenuating components: the incident power $P_0$
times the product of the transmittances the components would have on their own,
$$P_{\text{mix}}(x)=P_0\prod_i\frac{P_i(x)}{P_i(0)}.$$
This is the mathematical form of "noninteracting" (the components attenuate independently and
their transmittances multiply). -/
noncomputable def productBeam (P₀ : ℝ) {ι : Type*} [Fintype ι] (P : ι → ℝ → ℝ) : ℝ → ℝ :=
  fun x => P₀ * ∏ i, (P i x / P i 0)

/-- 【中文】示例：随浓度下降的摩尔吸光系数 $\varepsilon(C)=1/(1+C)$。只用于说明卡片最后一句
——吸光系数随浓度变化时线性不必保持。功率、浓度都取同一单位制下的纯数。

[English] Example of a molar absorptivity decreasing with concentration,
$\varepsilon(C)=1/(1+C)$. It only illustrates the last sentence of the card: when the absorptivity
depends on the concentration, linearity need not persist. Powers and concentrations are pure
numbers in one common unit system. -/
noncomputable def decliningAbsorptivity (C : ℝ) : ℝ := 1 / (1 + C)

/-- 【中文】示例中浓度为 $C$ 的样品对应的光束：单位入射功率，衰减系数
$k=\varepsilon(C)\,\ln 10\,C$（对每个固定的 $C$ 仍满足微分衰减定律）。

[English] The beam for the sample of concentration $C$ in the example: unit incident power and
attenuation coefficient $k=\varepsilon(C)\,\ln 10\,C$ (the differential attenuation law still holds
for each fixed $C$). -/
noncomputable def decliningBeam (C : ℝ) : ℝ → ℝ :=
  expBeam 1 (decliningAbsorptivity C * Real.log 10 * C)

/-- 【中文】示例中浓度为 $C$ 的样品在单位光程（$b=1$）内的十进制吸光度。

[English] The decadic absorbance of the sample of concentration $C$ over a unit path ($b=1$) in
the example. -/
noncomputable def decliningAbsorbance (C : ℝ) : ℝ := decadicAbsorbance 1 (decliningBeam C 1)


section Attenuation

/-- 【中文】指数因子的导数：$\dfrac{d}{dy}e^{ky}=k\,e^{ky}$。

[English] Derivative of the exponential factor: $\dfrac{d}{dy}e^{ky}=k\,e^{ky}$. -/
theorem hasDerivAt_expFactor (k : ℝ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (k * y)) (Real.exp (k * x) * k) x := by
  apply HasDerivAt.exp
  simpa using (hasDerivAt_id x).const_mul k

/-- 【中文】积分因子：满足定律时 $y\mapsto P(y)\,e^{ky}$ 在光程上每一点的导数都是零。

[English] Integrating factor: under the law, $y\mapsto P(y)\,e^{ky}$ has derivative zero at every
point of the path. -/
theorem hasDerivAt_integratingFactor {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b,
      HasDerivAt (fun y => P y * Real.exp (k * y)) 0 x := by
  intro x hx
  exact ((hlaw x hx).mul (hasDerivAt_expFactor k x)).congr_deriv (by ring)

/-- 【中文】积分因子是常数：$P(x)\,e^{kx}=P(0)$（$0\le x\le b$）。对 $x>0$ 在 $[0,x]$ 上用
Lagrange 中值定理。

[English] The integrating factor is constant: $P(x)\,e^{kx}=P(0)$ for $0\le x\le b$. For $x>0$ this
is Lagrange's mean value theorem on $[0,x]$. -/
theorem integratingFactor_const {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, P x * Real.exp (k * x) = P 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    simp
  · have hQ' := hasDerivAt_integratingFactor hlaw
    have hcont : ContinuousOn (fun y => P y * Real.exp (k * y)) (Set.Icc 0 x) :=
      (HasDerivAt.continuousOn hQ').mono (Set.Icc_subset_Icc (le_refl 0) hx.2)
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y => P y * Real.exp (k * y))
      (fun _ => (0 : ℝ)) h0 hcont
      (fun y hy => hQ' y (Set.Icc_subset_Icc (le_refl 0) hx.2 (Set.Ioo_subset_Icc_self hy)))
    have hzero : P 0 * Real.exp (k * 0) = P 0 := by simp
    rw [hzero] at hceq
    have h2 : (0 : ℝ) * (x - 0) = P x * Real.exp (k * x) - P 0 :=
      (eq_div_iff (sub_ne_zero.mpr h0.ne')).mp hceq
    rw [← sub_eq_zero, ← h2]
    ring

/-- 【中文】衰减定律的解（指数形式）：$P(x)=P(0)\,e^{-kx}$，$0\le x\le b$。这就是卡片所说的
“对浓度和光程的指数依赖”。不需要正性、不需要 $b>0$。

[English] Solution of the attenuation law (exponential form): $P(x)=P(0)\,e^{-kx}$ for
$0\le x\le b$. This is the "exponential dependence on concentration and optical path length" of the
card. Neither positivity nor $b>0$ is needed. -/
theorem solution {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, P x = P 0 * Real.exp (-(k) * x) := by
  intro x hx
  have h := integratingFactor_const hlaw x hx
  have h0 : Real.exp (-(k) * x) * Real.exp (k * x) = 1 := by
    rw [← Real.exp_add, show -(k) * x + k * x = 0 by ring, Real.exp_zero]
  apply (mul_right_cancel₀ (Real.exp_ne_zero (k * x)))
  rw [h, mul_assoc, h0, mul_one]

/-- 【中文】正性是推论：只要入射功率 $P(0)>0$，整条光程上 $P(x)>0$。

[English] Positivity is a conclusion: as soon as the incident power $P(0)$ is positive, $P(x)>0$
along the whole path. -/
theorem pos_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, 0 < P x := by
  intro x hx
  rw [solution hlaw x hx]
  positivity

/-- 【中文】参考光束满足定律：`expBeam P₀ k` 在任意区间上满足衰减系数为 $k$ 的微分衰减定律
（主定理的假设非空）。

[English] The reference beam satisfies the law: `expBeam P₀ k` satisfies the differential
attenuation law with coefficient $k$ on every interval (the hypotheses of the main theorems are
nonempty). -/
theorem expBeam_satisfies_law (P₀ k : ℝ) (b : ℝ) : attenuationLaw (expBeam P₀ k) k b := by
  intro x _
  have h : HasDerivAt (fun y => P₀ * Real.exp (-(k) * y))
      (P₀ * (Real.exp (-(k) * x) * -(k))) x :=
    (hasDerivAt_expFactor (-(k)) x).const_mul P₀
  exact h.congr_deriv (by simp only [expBeam]; ring)

/-- 【中文】参考光束的入射功率 $P_0$。

[English] The incident power of the reference beam is $P_0$. -/
theorem expBeam_zero (P₀ k : ℝ) : expBeam P₀ k 0 = P₀ := by
  simp [expBeam]

/-- 【中文】正入射功率的参考光束处处为正。

[English] The reference beam with positive incident power is positive everywhere. -/
theorem expBeam_pos {P₀ : ℝ} (hP0 : 0 < P₀) (k : ℝ) : ∀ x, 0 < expBeam P₀ k x := by
  intro x
  rw [expBeam]
  positivity

/-- 【中文】定律的解（透射比形式）：$P(x)/P(0)=e^{-kx}$。

[English] Solution of the law (transmittance form): $P(x)/P(0)=e^{-kx}$. -/
theorem transmittance_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) : P x / P 0 = Real.exp (-(k) * x) := by
  rw [solution hlaw x hx, mul_div_cancel_left₀ _ (ne_of_gt hP0)]

/-- 【中文】定律的解（对数形式）：$\ln\dfrac{P(0)}{P(x)}=k\,x$。取 $x=b$ 就是卡片的
$\ln(P_0/P_T)=\alpha bC$（$k=\alpha C$）。

[English] Solution of the law (logarithmic form): $\ln\dfrac{P(0)}{P(x)}=k\,x$. With $x=b$ this is
the card's $\ln(P_0/P_T)=\alpha bC$ (where $k=\alpha C$). -/
theorem log_ratio {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) : Real.log (P 0 / P x) = k * x := by
  rw [← inv_div, Real.log_inv, transmittance_of_law hP0 hlaw hx, Real.log_exp]
  ring

/-- 【中文】任意两点之间的指数之比：$P(x)/P(y)=e^{k(y-x)}$。

[English] Exponential ratio between any two points of the path: $P(x)/P(y)=e^{k(y-x)}$. -/
theorem exp_ratio_two_points {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    P x / P y = Real.exp (k * (y - x)) := by
  have key : Real.exp (k * (y - x)) * (P 0 * Real.exp (-(k) * y))
      = P 0 * Real.exp (-(k) * x) := by
    rw [mul_left_comm, ← Real.exp_add,
      show k * (y - x) + -(k) * y = -(k) * x by ring]
  rw [solution hlaw x hx, solution hlaw y hy,
    div_eq_iff (by positivity : P 0 * Real.exp (-(k) * y) ≠ 0)]
  exact key.symm

/-- 【中文】任意两点之间的对数之比：$\ln\dfrac{P(x)}{P(y)}=k\,(y-x)$（光程可加性的基础）。

[English] Logarithmic ratio between any two points of the path: $\ln\dfrac{P(x)}{P(y)}=k\,(y-x)$
(the basis of path additivity). -/
theorem log_ratio_two_points {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    Real.log (P x / P y) = k * (y - x) := by
  rw [exp_ratio_two_points hP0 hlaw hx hy, Real.log_exp]

/-- 【中文】光程上每一点处相对衰减率等于 $-k$：$P'(x)/P(x)=-k$（$P(0)>0$ 时）。

[English] The relative attenuation rate equals $-k$ at every point of the path:
$P'(x)/P(x)=-k$ (when $P(0)>0$). -/
theorem deriv_div_self_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, deriv P x / P x = -(k) := by
  intro x hx
  rw [(hlaw x hx).deriv]
  exact mul_div_cancel_right₀ _ (ne_of_gt (pos_of_law hP0 hlaw x hx))

/-- 【中文】对数光束的导数：$(\ln P)'=-k$ 在 $[0,b]$ 上处处成立（$P(0)>0$ 时）。这是“沿光程
积分”时被积函数的来源。

[English] Derivative of the logarithmic beam: $(\ln P)'=-k$ holds on all of $[0,b]$ (when
$P(0)>0$). This is the integrand of the "integration over the path". -/
theorem hasDerivAt_log_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, HasDerivAt (fun x => Real.log (P x)) (-(k)) x := by
  intro x hx
  have hpx := pos_of_law hP0 hlaw x hx
  exact ((hlaw x hx).log (ne_of_gt hpx)).congr_deriv
    (mul_div_cancel_right₀ _ (ne_of_gt hpx))

end Attenuation


section Absorbance

/-- 【中文】换底：$-\ln T=\ln(P_0/P_T)$（$P_0,P_T>0$）。

[English] Change of base: $-\ln T=\ln(P_0/P_T)$ (for $P_0,P_T>0$). -/
theorem neg_log_transmittance {P₀ P_T : ℝ} (hP0 : 0 < P₀) (hPT : 0 < P_T) :
    -(Real.log (transmittance P₀ P_T)) = Real.log (P₀ / P_T) := by
  rw [transmittance, Real.log_div (ne_of_gt hP0) (ne_of_gt hPT),
    Real.log_div (ne_of_gt hPT) (ne_of_gt hP0)]
  ring

/-- 【中文】十进制吸光度的换底公式：$A=\dfrac{\ln(P_0/P_T)}{\ln 10}$（$P_0,P_T>0$）。

[English] Change-of-base formula for the decadic absorbance:
$A=\dfrac{\ln(P_0/P_T)}{\ln 10}$ (for $P_0,P_T>0$). -/
theorem decadicAbsorbance_eq {P₀ P_T : ℝ} (hP0 : 0 < P₀) (hPT : 0 < P_T) :
    decadicAbsorbance P₀ P_T = Real.log (P₀ / P_T) / Real.log 10 := by
  rw [decadicAbsorbance, neg_log_transmittance hP0 hPT]

/-- 【中文】$\ln 10\ne 0$（$\alpha$ 与 $\varepsilon$ 的换算要除以它）。

[English] $\ln 10\ne0$ (the conversion between $\alpha$ and $\varepsilon$ divides by it). -/
theorem log_ten_ne_zero : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))

/-- 【中文】吸光度与透射比互逆：$10^{-A}=T=P_T/P_0$（$P_0,P_T>0$）。`Real.rpow` 是以正实数为底
的实数幂。

[English] Absorbance and transmittance are inverse to each other: $10^{-A}=T=P_T/P_0$ (for
$P_0,P_T>0$). `Real.rpow` is the real power with positive base. -/
theorem transmittance_of_decadicAbsorbance {P₀ P_T : ℝ} (hP0 : 0 < P₀) (hPT : 0 < P_T) :
    (10 : ℝ) ^ (-(decadicAbsorbance P₀ P_T)) = P_T / P₀ := by
  have h1 : Real.log 10 * -(Real.log (P₀ / P_T) / Real.log 10) = -Real.log (P₀ / P_T) := by
    rw [mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ log_ten_ne_zero]
  rw [decadicAbsorbance_eq hP0 hPT, Real.rpow_def_of_pos (by norm_num), h1,
    Real.log_div (ne_of_gt hP0) (ne_of_gt hPT), neg_sub, Real.exp_sub,
    Real.exp_log hPT, Real.exp_log hP0]

/-- 【中文】满足定律的光束从入口到 $x$ 的吸光度：$A=k\,x/\ln 10$。

[English] Absorbance of a beam satisfying the law, from the entrance to $x$: $A=k\,x/\ln 10$. -/
theorem decadicAbsorbance_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    decadicAbsorbance (P 0) (P x) = k * x / Real.log 10 := by
  rw [decadicAbsorbance_eq hP0 (pos_of_law hP0 hlaw x hx), log_ratio hP0 hlaw hx]

/-- 【中文】满足定律的光束在任意两点 $x<y$ 间的吸光度：$A=k\,(y-x)/\ln 10$。

[English] Absorbance of a beam satisfying the law between any two points $x<y$ of the path:
$A=k\,(y-x)/\ln 10$. -/
theorem decadicAbsorbance_two_points {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    decadicAbsorbance (P x) (P y) = k * (y - x) / Real.log 10 := by
  rw [decadicAbsorbance_eq (pos_of_law hP0 hlaw x hx) (pos_of_law hP0 hlaw y hy),
    log_ratio_two_points hP0 hlaw hx hy]

/-- 【中文】沿光程的积分（微积分基本定理）：若 $P(0)>0$ 且 $P'=-kP$ 在 $[0,b]$ 上成立（$b>0$），
则
$$\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-k\,b .$$
左端就是 $\int dP/P$；被积函数在 $[0,b]$ 上恒等于 $-k$（`deriv_div_self_of_law`），而
$\ln P$ 的导数也等于 $-k$（`hasDerivAt_log_of_law`），对它用微积分基本定理
`intervalIntegral.integral_eq_sub_of_hasDerivAt`。

[English] Integration along the path (fundamental theorem of calculus): if $P(0)>0$ and
$P'=-kP$ holds on $[0,b]$ (with $b>0$), then
$$\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-k\,b .$$
The left side is $\int dP/P$; the integrand equals $-k$ everywhere on $[0,b]$
(`deriv_div_self_of_law`), the derivative of $\ln P$ also equals $-k$ (`hasDerivAt_log_of_law`),
and the fundamental theorem of calculus `intervalIntegral.integral_eq_sub_of_hasDerivAt` is
applied to it. -/
theorem integral_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    (hb : 0 < b) :
    (∫ x in 0..b, deriv P x / P x) = Real.log (P b) - Real.log (P 0) ∧
      (∫ x in 0..b, deriv P x / P x) = -(k) * b := by
  have hmem : Set.uIoc 0 b ⊆ Set.Icc 0 b :=
    Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hb.le])
  have hcongr : (∫ x in 0..b, deriv P x / P x) = ∫ x in 0..b, -(k) :=
    intervalIntegral.integral_congr_ae
      (MeasureTheory.ae_of_all volume
        (fun x hx => deriv_div_self_of_law hP0 hlaw x (hmem hx)))
  have hderiv : ∀ x ∈ Set.uIcc 0 b, HasDerivAt (fun x => Real.log (P x)) (-(k)) x := by
    intro x hx
    rw [Set.uIcc_of_le hb.le] at hx
    exact hasDerivAt_log_of_law hP0 hlaw x hx
  have hFTC : (∫ y in 0..b, -(k)) = Real.log (P b) - Real.log (P 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  have hconst : (∫ y in 0..b, -(k)) = -(k) * b := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  constructor
  · rw [hcongr]
    exact hFTC
  · rw [hcongr]
    exact hconst

/-- 【中文】kernel 接口 `interface` 的摩尔吸光系数字段：$\varepsilon=\alpha/\ln 10$（定义展开）。

[English] Molar-absorptivity field of the kernel interface `interface`:
$\varepsilon=\alpha/\ln 10$ (definitional unfolding). -/
theorem interface_molarAbsorptivity (α b : ℝ) (hα : 0 ≤ α) (hb : 0 < b) :
    (interface α b hα hb).molarAbsorptivity = absorptivity α := rfl

/-- 【中文】kernel 接口 `interface` 的光程字段：$b$（定义展开）。

[English] Path-length field of the kernel interface `interface`: $b$ (definitional unfolding). -/
theorem interface_pathLength (α b : ℝ) (hα : 0 ≤ α) (hb : 0 < b) :
    (interface α b hα hb).pathLength = b := rfl

/-- 【中文】kernel 接口 `interface` 的吸光度（kernel 的 `absorbance`）：$A=\alpha\,C\,b/\ln 10$，
即 $\varepsilon\,b\,C$。

[English] Absorbance of the kernel interface `interface` (the kernel's `absorbance`):
$A=\alpha\,C\,b/\ln 10$, i.e. $\varepsilon\,b\,C$. -/
theorem interface_absorbance (α b : ℝ) (hα : 0 ≤ α) (hb : 0 < b) (C : ℝ) :
    (interface α b hα hb).absorbance C = α * C * b / Real.log 10 := by
  rw [ChemLean.Kernel.BeerLambertInterface.absorbance, interface_molarAbsorptivity,
    interface_pathLength, absorptivity]
  simp only [div_eq_mul_inv]
  ring

/-- 【中文】$\varepsilon\ln 10=\alpha$：kernel 接口的摩尔吸光系数乘以 $\ln 10$ 回到微分定律的
比例常数。

[English] $\varepsilon\ln 10=\alpha$: the molar absorptivity of the kernel interface times
$\ln 10$ is the proportionality constant of the differential law. -/
theorem interface_molarAbsorptivity_mul_log (α b : ℝ) (hα : 0 ≤ α) (hb : 0 < b) :
    (interface α b hα hb).molarAbsorptivity * Real.log 10 = α := by
  rw [interface_molarAbsorptivity, absorptivity, div_mul_cancel₀ _ log_ten_ne_zero]

/-- 【中文】对任意 kernel 接口 `B`，由它的摩尔吸光系数与光程构造等价的 `interface`，二者吸光度
相同（“解包”与“实例化”两种用法之间的桥）。

[English] For any kernel interface `B`, the `interface` built from its molar absorptivity and path
length has the same absorbance (the bridge between the "unpacked" and "instantiated" uses). -/
theorem interface_of_interface_absorbance (B : ChemLean.Kernel.BeerLambertInterface) (C : ℝ) :
    (interface (B.molarAbsorptivity * Real.log 10) B.pathLength
        (mul_nonneg B.molarAbsorptivity_nonneg (le_of_lt (Real.log_pos (by norm_num))))
        B.pathLength_pos).absorbance C = B.absorbance C := by
  rw [interface_absorbance, ChemLean.Kernel.BeerLambertInterface.absorbance]
  field_simp

end Absorbance

section Main

/-- 【中文】**主定理（Beer–Lambert 定律）**：设单色光束的功率 $P$ 沿光程 $[0,b]$ 满足微分衰减定律
$P'(x)=-\alpha C\,P(x)$（即 $dP/P=-\alpha C\,dx$），入射功率 $P(0)>0$，$\alpha\ge0$，$b>0$。
则由光强定义的十进制吸光度
$$A=-\log_{10}\frac{P(b)}{P(0)}$$
等于共享 kernel 接口的吸光度 $\varepsilon\,b\,C$，其中摩尔吸光系数
$\varepsilon=\alpha/\ln 10$。正性 $P(x)>0$ 沿整条光程是推论而不是假设。

[English] **Main theorem (Beer–Lambert law)**: let a monochromatic beam of power $P$ satisfy the
differential attenuation law $P'(x)=-\alpha C\,P(x)$ (i.e. $dP/P=-\alpha C\,dx$) along the path
$[0,b]$, with incident power $P(0)>0$, $\alpha\ge0$ and $b>0$. Then the decadic absorbance defined
from the beam powers,
$$A=-\log_{10}\frac{P(b)}{P(0)},$$
equals the absorbance $\varepsilon\,b\,C$ of the shared kernel interface, with molar absorptivity
$\varepsilon=\alpha/\ln 10$. Positivity $P(x)>0$ along the whole path is a conclusion, not a
hypothesis. -/
theorem beer_lambert_law {P : ℝ → ℝ} {α b C : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * C) b) :
    decadicAbsorbance (P 0) (P b) = (interface α b hα hb).absorbance C := by
  rw [decadicAbsorbance_of_law hP0 hlaw (Set.right_mem_Icc.mpr hb.le), interface_absorbance]

/-- 【中文】沿光程积分的对数形式（卡片）：$\ln(P_0/P_T)=\alpha\,b\,C$。这里用指数解来证；
“积分”本身见 `integral_form`。只需要 $P(0)>0$ 与 $b\ge0$。

[English] Logarithmic form of the integration over the path (card): $\ln(P_0/P_T)=\alpha\,b\,C$.
It is derived here from the exponential solution; the "integration" itself is `integral_form`.
Only $P(0)>0$ and $b\ge0$ are needed. -/
theorem log_form {P : ℝ → ℝ} {α b C : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * C) b)
    (hb : 0 ≤ b) : Real.log (P 0 / P b) = α * b * C := by
  rw [log_ratio hP0 hlaw (Set.right_mem_Icc.mpr hb)]
  ring

/-- 【中文】沿光程的积分（卡片：“沿光程 $b$ 积分”）：把 $dP/P=P'(x)/P(x)$ 从 $0$ 积到 $b$，由微积分
基本定理得
$$\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-\alpha\,C\,b .$$

[English] Integration over the path (card: "integration over path $b$"): integrating
$dP/P=P'(x)/P(x)$ from $0$ to $b$, the fundamental theorem of calculus gives
$$\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-\alpha\,C\,b .$$ -/
theorem integral_form {P : ℝ → ℝ} {α b C : ℝ} (hP0 : 0 < P 0) (hb : 0 < b)
    (hlaw : attenuationLaw P (α * C) b) :
    (∫ x in 0..b, deriv P x / P x) = Real.log (P b) - Real.log (P 0) ∧
      (∫ x in 0..b, deriv P x / P x) = -(α * b * C) := by
  refine ⟨(integral_of_law hP0 hlaw hb).1, ?_⟩
  rw [(integral_of_law hP0 hlaw hb).2]
  ring

/-- 【中文】指数形式（卡片）：$P_T/P_0=10^{-\varepsilon bC}$，即透射比对浓度和光程的指数依赖。

[English] Exponential form (card): $P_T/P_0=10^{-\varepsilon bC}$, i.e. the exponential dependence
of the transmittance on concentration and path length. -/
theorem transmittance_pow {P : ℝ → ℝ} {α b C : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * C) b) :
    P b / P 0 = (10 : ℝ) ^ (-(interface α b hα hb).absorbance C) := by
  have h := (transmittance_of_decadicAbsorbance hP0
    (pos_of_law hP0 hlaw _ (Set.right_mem_Icc.mpr hb.le))).symm
  rw [beer_lambert_law hα hb hP0 hlaw] at h
  exact h

/-- 【中文】卡片三个恒等式的合并形式：$\ln(P_0/P_T)=\alpha bC$、$A=\varepsilon bC$、
$P_T/P_0=10^{-\varepsilon bC}$。

[English] The three identities of the card collected in one statement: $\ln(P_0/P_T)=\alpha bC$,
$A=\varepsilon bC$ and $P_T/P_0=10^{-\varepsilon bC}$. -/
theorem beer_lambert {P : ℝ → ℝ} {α b C : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * C) b) :
    Real.log (P 0 / P b) = α * b * C ∧
      decadicAbsorbance (P 0) (P b) = (interface α b hα hb).absorbance C ∧
      P b / P 0 = (10 : ℝ) ^ (-(interface α b hα hb).absorbance C) :=
  ⟨log_form hP0 hlaw hb.le, beer_lambert_law hα hb hP0 hlaw, transmittance_pow hα hb hP0 hlaw⟩

/-- 【中文】主定理的“解包”形式：对共享 kernel 的任意 `BeerLambertInterface B`（摩尔吸光系数
$\varepsilon$、光程 $b$ 为它的字段），若光束在 $[0,b]$ 上满足比例常数为 $\varepsilon\ln 10$ 的
微分衰减定律，则吸光度 $A$ 等于 `B.absorbance C` 且 $P_T/P_0=10^{-A}$。与由 $\alpha$ 构造
`interface` 的“实例化”形式 `beer_lambert_law` 通过 `interface_of_interface_absorbance` 相连。

[English] "Unpacked" form of the main theorem: for an arbitrary `BeerLambertInterface B` of the
shared kernel (with molar absorptivity $\varepsilon$ and path length $b$ as its fields), if the beam
satisfies the differential attenuation law with proportionality constant $\varepsilon\ln 10$ on
$[0,b]$, then the absorbance $A$ equals `B.absorbance C` and $P_T/P_0=10^{-A}$. It is linked to the
"instantiated" form `beer_lambert_law`, which builds `interface` from $\alpha$, by
`interface_of_interface_absorbance`. -/
theorem beer_lambert_of_interface {P : ℝ → ℝ} (B : ChemLean.Kernel.BeerLambertInterface) {C : ℝ}
    (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (B.molarAbsorptivity * Real.log 10 * C) B.pathLength) :
    decadicAbsorbance (P 0) (P B.pathLength) = B.absorbance C ∧
      P B.pathLength / P 0 = (10 : ℝ) ^ (-(B.absorbance C)) := by
  have hB := beer_lambert_law (α := B.molarAbsorptivity * Real.log 10) (b := B.pathLength) (C := C)
    (mul_nonneg B.molarAbsorptivity_nonneg (le_of_lt (Real.log_pos (by norm_num))))
    B.pathLength_pos hP0 hlaw
  rw [interface_of_interface_absorbance] at hB
  refine ⟨hB, ?_⟩
  rw [← hB]
  exact (transmittance_of_decadicAbsorbance hP0
    (pos_of_law hP0 hlaw _ (Set.right_mem_Icc.mpr B.pathLength_pos.le))).symm

/-- 【中文】指数解本身：$P(x)=P(0)\,e^{-\alpha Cx}$（$0\le x\le b$），即“对浓度和光程的指数依赖”。

[English] The exponential solution itself: $P(x)=P(0)\,e^{-\alpha Cx}$ for $0\le x\le b$, i.e. the
"exponential dependence on concentration and optical path length". -/
theorem exponential_solution {P : ℝ → ℝ} {α b C : ℝ} (hlaw : attenuationLaw P (α * C) b) :
    ∀ x ∈ Set.Icc 0 b, P x = P 0 * Real.exp (-(α * C) * x) :=
  solution hlaw

end Main
end Beer
