/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs/Absorbance.lean — 吸光度与透射比的代数、沿光程的积分 / absorbance and transmittance
  algebra, integration along the path

  【中文】本模块给出由光强定义的十进制吸光度 `decadicAbsorbance` 的基本代数，并把卡片的
  “沿光程 $b$ 积分”做成微积分基本定理的结论：
  * `neg_log_transmittance`、`decadicAbsorbance_eq`：$A=\ln(P_0/P_T)/\ln 10$（换底公式）；
  * `transmittance_of_decadicAbsorbance`：$10^{-A}=P_T/P_0$；
  * `decadicAbsorbance_of_law`、`decadicAbsorbance_two_points`：满足定律的光束在任意两点间的
    吸光度 $A=k\,(y-x)/\ln 10$；
  * `integral_of_law`：$\displaystyle\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-k\,b$，
    即 $\int dP/P=-\alpha C\int dx$；
  * `interface_absorbance` 等：由 $\alpha$、$b$ 构造的 kernel 接口 `interface` 的投影与吸光度。

  [English] This module develops the basic algebra of the decadic absorbance `decadicAbsorbance`
  defined from the beam powers and turns the card's "integration over the path $b$" into a
  conclusion of the fundamental theorem of calculus:
  * `neg_log_transmittance`, `decadicAbsorbance_eq`: $A=\ln(P_0/P_T)/\ln 10$ (change of base);
  * `transmittance_of_decadicAbsorbance`: $10^{-A}=P_T/P_0$;
  * `decadicAbsorbance_of_law`, `decadicAbsorbance_two_points`: for a beam satisfying the law,
    the absorbance between any two points is $A=k\,(y-x)/\ln 10$;
  * `integral_of_law`: $\displaystyle\int_0^b\frac{P'(x)}{P(x)}\,dx=\ln P(b)-\ln P(0)=-k\,b$,
    i.e. $\int dP/P=-\alpha C\int dx$;
  * `interface_absorbance` and the projections of the kernel interface `interface` built from
    $\alpha$ and $b$.
-/
import Proofs.Attenuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory

namespace Beer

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

end Beer
