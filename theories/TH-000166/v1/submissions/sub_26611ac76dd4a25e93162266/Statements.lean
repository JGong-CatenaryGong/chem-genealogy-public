/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Statements.lean — 公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐句对应 Theory Card：
  1. 微分定律：$dP/P=-\alpha C\,dx$ 是主定理的显式假设 `Beer.attenuationLaw P (α * C) b`
     （把 $dP/P$ 读作沿光程的常微分方程 $P'=-\alpha C\,P$）；
  2. 主定理（**primary declaration**）：$A=-\log_{10}(P_T/P_0)=\varepsilon bC$
     （`beer_lambert_law`，吸光度 $A=\varepsilon bC$ 用共享 kernel 的
     `ChemLean.Kernel.BeerLambertInterface.absorbance`，$\varepsilon=\alpha/\ln 10$）；
  3. 沿光程积分：$\ln(P_0/P_T)=\alpha bC$（`log_form`），以及积分形式
     $\int_0^bP'(x)/P(x)\,dx=\ln P(b)-\ln P(0)=-\alpha Cb$（`integral_form`）；
  4. 指数形式：$P_T/P_0=10^{-\varepsilon bC}$（`transmittance_pow`）；三个恒等式的合并形式
     `beer_lambert`；
  5. kernel 接口的“解包”形式：任意 `BeerLambertInterface B`（`beer_lambert_of_interface`）；
  6. 线性：吸光度对光程的线性（`absorbance_linear_in_path`）、对浓度的可加
     （`absorbance_additive_concentration`、kernel 接口上的 `absorbance_add_concentration`）、
     相邻光程层的可加性（`path_additivity`、`transmittance_mul`）；
  7. 加和性：$n$ 种非相互作用组分 $A_{\text{mix}}=\sum_{i=1}^n\varepsilon_ibC_i$
     （`absorbance_additive`；一般有限组分类型 `absorbance_additive_fintype`；两组分形式
     `absorbance_additive_two`；由“透射比相乘”构造的 `absorbance_additive_of_independent`；
     透射比之积 `transmittance_prod`；合并形式 `mixture_law`）；
  8. 适用范围：吸光系数随浓度变化时线性不必保持（`not_linear_of_concentration_dependence`）。

  [English] This module is the statement layer for relation analysis and human readers, mirroring
  the Theory Card sentence by sentence:
  1. differential law: $dP/P=-\alpha C\,dx$ is the explicit hypothesis
     `Beer.attenuationLaw P (α * C) b` of the main theorem (reading $dP/P$ as the ordinary
     differential equation $P'=-\alpha C\,P$ along the path);
  2. main theorem (**primary declaration**): $A=-\log_{10}(P_T/P_0)=\varepsilon bC$
     (`beer_lambert_law`; the absorbance $A=\varepsilon bC$ is the shared kernel's
     `ChemLean.Kernel.BeerLambertInterface.absorbance`, with $\varepsilon=\alpha/\ln 10$);
  3. integration over the path: $\ln(P_0/P_T)=\alpha bC$ (`log_form`) and the integral form
     $\int_0^bP'(x)/P(x)\,dx=\ln P(b)-\ln P(0)=-\alpha Cb$ (`integral_form`);
  4. exponential form: $P_T/P_0=10^{-\varepsilon bC}$ (`transmittance_pow`); the three identities
     collected in `beer_lambert`;
  5. "unpacked" form on the kernel interface: any `BeerLambertInterface B`
     (`beer_lambert_of_interface`);
  6. linearity: in the path length (`absorbance_linear_in_path`), additivity in the concentration
     (`absorbance_additive_concentration`, `absorbance_add_concentration` on the kernel interface),
     additivity over consecutive layers (`path_additivity`, `transmittance_mul`);
  7. additivity: $n$ noninteracting components, $A_{\text{mix}}=\sum_{i=1}^n\varepsilon_ibC_i$
     (`absorbance_additive`; general finite component type `absorbance_additive_fintype`;
     two-component form `absorbance_additive_two`; the constructive form from multiplying
     transmittances `absorbance_additive_of_independent`; product of transmittances
     `transmittance_prod`; collected in `mixture_law`);
  8. range of validity: linearity need not persist when the absorptivity depends on the
     concentration (`not_linear_of_concentration_dependence`).
-/
import Proofs

open Set MeasureTheory

namespace Beer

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

section Linearity

/-- 【中文】吸光度对光程的线性：沿同一光束，$[0,x]$ 段的吸光度等于 $\varepsilon\,C\,x$
（$\varepsilon=$ `absorptivity α`），与 $x$ 成正比。

[English] Linearity of the absorbance in the path length: along the same beam, the absorbance of
the segment $[0,x]$ is $\varepsilon\,C\,x$ (with $\varepsilon=$ `absorptivity α`), proportional to
$x$. -/
theorem absorbance_linear_in_path {P : ℝ → ℝ} {α b C : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (α * C) b) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    decadicAbsorbance (P 0) (P x) = absorptivity α * C * x := by
  rw [decadicAbsorbance_of_law hP0 hlaw hx, absorptivity]
  ring

/-- 【中文】吸光度对浓度的可加性（同一分析物的两份贡献）：$A(C_1+C_2)=A(C_1)+A(C_2)$，其中
$A(C)=\varepsilon\,b\,C$ 是 kernel 接口 `interface α b` 的吸光度。这是两组分加和性
`absorbance_additive_two` 在 $\alpha_1=\alpha_2=\alpha$ 时的特例，也是卡片所说的“对浓度线性”。

[English] Additivity of the absorbance in the concentration (two contributions of the same
analyte): $A(C_1+C_2)=A(C_1)+A(C_2)$, where $A(C)=\varepsilon\,b\,C$ is the absorbance of the
kernel interface `interface α b`. It is the case $\alpha_1=\alpha_2=\alpha$ of the two-component
additivity `absorbance_additive_two`, and it is what the card means by "linear in concentration". -/
theorem absorbance_additive_concentration {P : ℝ → ℝ} {α b C₁ C₂ : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * (C₁ + C₂)) b) :
    decadicAbsorbance (P 0) (P b)
      = (interface α b hα hb).absorbance C₁ + (interface α b hα hb).absorbance C₂ := by
  have hlaw' : attenuationLaw P (α * C₁ + α * C₂) b := by
    rw [← mul_add]
    exact hlaw
  exact absorbance_additive_two hα hα hb hP0 hlaw'

/-- 【中文】kernel 接口的吸光度对浓度可加：`B.absorbance (C₁ + C₂) = B.absorbance C₁ + B.absorbance C₂`
（kernel 的 `absorbance` 是零截距的仿射响应 `toAffineResponse`）。

[English] The absorbance of a kernel interface is additive in the concentration:
`B.absorbance (C₁ + C₂) = B.absorbance C₁ + B.absorbance C₂` (the kernel's
`absorbance` is the affine response `toAffineResponse` with zero intercept). -/
theorem absorbance_add_concentration (B : ChemLean.Kernel.BeerLambertInterface) (C₁ C₂ : ℝ) :
    B.absorbance (C₁ + C₂) = B.absorbance C₁ + B.absorbance C₂ := by
  rw [ChemLean.Kernel.BeerLambertInterface.absorbance, ChemLean.Kernel.BeerLambertInterface.absorbance,
    ChemLean.Kernel.BeerLambertInterface.absorbance]
  ring

/-- 【中文】测得的吸光度正是 kernel 接口的仿射测量响应：
`decadicAbsorbance (P 0) (P b) = (interface α b hα hb).toAffineResponse.response C`
（复用 kernel 的 `BeerLambertInterface.absorbance_eq_affine`）。

[English] The measured absorbance is exactly the affine measurement response of the kernel
interface: `decadicAbsorbance (P 0) (P b) = (interface α b hα hb).toAffineResponse.response C`
(reusing the kernel's `BeerLambertInterface.absorbance_eq_affine`). -/
theorem absorbance_eq_affine_response {P : ℝ → ℝ} {α b C : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hP0 : 0 < P 0) (hlaw : attenuationLaw P (α * C) b) :
    decadicAbsorbance (P 0) (P b) = (interface α b hα hb).toAffineResponse.response C := by
  rw [beer_lambert_law hα hb hP0 hlaw]
  exact ChemLean.Kernel.BeerLambertInterface.absorbance_eq_affine _ _

end Linearity

section Mixtures

/-- 【中文】**吸光度加和性**（卡片：$n$ 种非相互作用吸收组分）：若混合光束满足总衰减系数为
$\sum_i\alpha_iC_i$ 的微分衰减定律，则
$$A_{\text{mix}}=\sum_{i=1}^n\varepsilon_i\,b\,C_i,\qquad\varepsilon_i=\alpha_i/\ln 10 .$$
“非相互作用”的数学内容正是总衰减系数等于各组分之和（等价的构造式见
`absorbance_additive_of_independent`）。

[English] **Absorbance additivity** (card: $n$ noninteracting absorbing components): if the mixture
beam satisfies the differential attenuation law with total attenuation coefficient
$\sum_i\alpha_iC_i$, then
$$A_{\text{mix}}=\sum_{i=1}^n\varepsilon_i\,b\,C_i,\qquad\varepsilon_i=\alpha_i/\ln 10 .$$
The mathematical content of "noninteracting" is precisely that the total attenuation coefficient
is the sum of the components' (the equivalent constructive form is
`absorbance_additive_of_independent`). -/
theorem absorbance_additive {P : ℝ → ℝ} {n : ℕ} {α c : Fin n → ℝ} {b : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : 0 < b) (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (∑ i, α i * c i) b) :
    decadicAbsorbance (P 0) (P b) = ∑ i, (interface (α i) b (hα i) hb).absorbance (c i) :=
  absorbance_additive_fintype hα hb hP0 hlaw

/-- 【中文】混合物的三个恒等式的合并形式：
$\ln(P_0/P_{\text{mix}})=b\sum_i\alpha_iC_i$、$A_{\text{mix}}=\sum_i\varepsilon_ibC_i$、
$P_{\text{mix}}/P_0=\prod_i10^{-\varepsilon_ibC_i}$（透射比相乘）。

[English] The three mixture identities collected in one statement:
$\ln(P_0/P_{\text{mix}})=b\sum_i\alpha_iC_i$, $A_{\text{mix}}=\sum_i\varepsilon_ibC_i$ and
$P_{\text{mix}}/P_0=\prod_i10^{-\varepsilon_ibC_i}$ (transmittances multiply). -/
theorem mixture_law {P : ℝ → ℝ} {n : ℕ} {α c : Fin n → ℝ} {b : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : 0 < b) (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P (∑ i, α i * c i) b) :
    Real.log (P 0 / P b) = b * ∑ i, α i * c i ∧
      decadicAbsorbance (P 0) (P b) = ∑ i, (interface (α i) b (hα i) hb).absorbance (c i) ∧
      P b / P 0 = ∏ i, (10 : ℝ) ^ (-(interface (α i) b (hα i) hb).absorbance (c i)) := by
  refine ⟨?_, absorbance_additive hα hb hP0 hlaw, transmittance_prod hα hb hP0 hlaw⟩
  rw [log_ratio hP0 hlaw (Set.right_mem_Icc.mpr hb.le)]
  ring

end Mixtures

section Limits

/-- 【中文】示例中浓度为 $C$ 的样品的吸光度具有 Beer–Lambert 的形式 $A=\varepsilon(C)\,b\,C$
（$b=1$，$C\ge0$），只是 $\varepsilon$ 本身随 $C$ 变化。

[English] In the example, the absorbance of the sample of concentration $C$ has the Beer–Lambert
form $A=\varepsilon(C)\,b\,C$ (with $b=1$, $C\ge0$); only $\varepsilon$ itself varies with $C$. -/
theorem declining_absorbance_interface {C : ℝ} (hC : 0 ≤ C) :
    decliningAbsorbance C = (interface (decliningAbsorptivity C * Real.log 10) 1
      (mul_nonneg (decliningAbsorptivity_nonneg hC) (le_of_lt (Real.log_pos (by norm_num))))
      (by norm_num)).absorbance C := by
  rw [declining_absorbance_eq, interface_absorbance]
  have h : decliningAbsorptivity C * Real.log 10 * C * 1
      = decliningAbsorptivity C * C * Real.log 10 := by ring
  rw [h, mul_div_cancel_right₀ _ log_ten_ne_zero]

/-- 【中文】**适用范围（卡片最后一句）**：取随浓度下降的摩尔吸光系数
$\varepsilon(C)=1/(1+C)$。对每个浓度 $C$，样品光束都满足微分衰减定律，吸光度也具有
$A=\varepsilon(C)\,C$ 的形式；但 $A(2)=2/3\ne 2\,A(1)=1$。所以“吸光度对浓度线性”不是微分定律
本身的推论，它依赖吸光系数与浓度无关。

[English] **Range of validity (last sentence of the card)**: take the molar absorptivity
$\varepsilon(C)=1/(1+C)$, which decreases with concentration. For every concentration $C$ the
sample beam satisfies the differential attenuation law and the absorbance has the form
$A=\varepsilon(C)\,C$; nevertheless $A(2)=2/3\ne2\,A(1)=1$. Hence "the absorbance is linear in the
concentration" is not a consequence of the differential law alone; it relies on the absorptivity
being independent of the concentration. -/
theorem not_linear_of_concentration_dependence :
    (∀ C : ℝ, attenuationLaw (decliningBeam C) (decliningAbsorptivity C * Real.log 10 * C) 1) ∧
      (∀ C : ℝ, decliningAbsorbance C = decliningAbsorptivity C * C) ∧
      decliningAbsorptivity 2 < decliningAbsorptivity 1 ∧
      decliningAbsorbance 2 ≠ 2 * decliningAbsorbance 1 :=
  ⟨declining_holds_law, declining_absorbance_eq, decliningAbsorptivity_decreases,
    declining_not_linear⟩

end Limits

end Beer
