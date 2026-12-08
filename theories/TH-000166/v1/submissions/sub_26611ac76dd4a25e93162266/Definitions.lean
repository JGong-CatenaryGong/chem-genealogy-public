/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Definitions.lean — 定义层 / definitions

  【中文】本模块只放定义，不含定理。吸光度的定义式 $A=\varepsilon bC$ 直接复用共享 kernel 的
  `ChemLean.Kernel.BeerLambertInterface`（`ChemLean.Kernel.Response`），这里不重写，只补充
  kernel 没有的概念：
  * `transmittance`：透射比 $T=P_T/P_0$；
  * `decadicAbsorbance`：由光强定义的以 10 为底的吸光度 $A=-\log_{10}(P_T/P_0)$；
  * `expBeam`：指数参考光束 $P(x)=P_0\,e^{-kx}$；
  * `attenuationLaw`：微分衰减定律 $dP/P=-k\,dx$ 的严格形式（沿光程 $[0,b]$ 的常微分方程）；
  * `absorptivity`：摩尔吸光系数 $\varepsilon=\alpha/\ln 10$；
  * `interface`：由比例常数 $\alpha$ 与光程 $b$ 构造的 kernel `BeerLambertInterface`；
  * `productBeam`：各组分透射比相乘得到的混合物光束；
  * `decliningAbsorptivity`、`decliningBeam`、`decliningAbsorbance`：吸光系数随浓度变化的
    示例（用于卡片最后一句的适用范围）。

  [English] This module contains definitions only, no theorems. The absorbance formula
  $A=\varepsilon bC$ is reused from the shared kernel structure
  `ChemLean.Kernel.BeerLambertInterface` (`ChemLean.Kernel.Response`) and is not redefined here;
  only concepts missing from the kernel are added:
  * `transmittance`: the transmittance $T=P_T/P_0$;
  * `decadicAbsorbance`: the decadic absorbance defined from the beam powers,
    $A=-\log_{10}(P_T/P_0)$;
  * `expBeam`: the exponential reference beam $P(x)=P_0\,e^{-kx}$;
  * `attenuationLaw`: the rigorous form of the differential attenuation law $dP/P=-k\,dx$
    (an ordinary differential equation along the path interval $[0,b]$);
  * `absorptivity`: the molar absorptivity $\varepsilon=\alpha/\ln 10$;
  * `interface`: the kernel `BeerLambertInterface` built from the proportionality constant
    $\alpha$ and the path length $b$;
  * `productBeam`: the mixture beam obtained by multiplying the component transmittances;
  * `decliningAbsorptivity`, `decliningBeam`, `decliningAbsorbance`: an example in which the
    absorptivity depends on the concentration (used for the range-of-validity sentence of the card).
-/
import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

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

end Beer
