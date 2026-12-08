/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Root module of the formalization artifact. / 形式化工件的根模块。

  【中文】卡片陈述：对穿过厚度为 $dx$ 的无穷薄样品层的单色光束，$dP/P=-\alpha C\,dx$，其中 $C$
  为分析物浓度，$\alpha$ 为比例常数。沿光程 $b$ 积分得 $\ln(P_0/P_T)=\alpha bC$ 及
  $A=-\log_{10}(P_T/P_0)=\varepsilon bC$，其中 $A$ 为以 10 为底的吸光度，$\varepsilon$ 为摩尔
  吸光系数。因此 $P_T/P_0=10^{-\varepsilon bC}$。对 $n$ 种非相互作用吸收组分，
  $A_{\text{mix}}=\sum_{i=1}^n\varepsilon_ibC_i$。这些关系要求可忽略饱和、散射、杂散光、
  多色性和化学转化，属于极限定律。高浓度或吸光系数随浓度变化时不保证线性。

  [English] Card statement: for a monochromatic beam of power $P$ through an infinitesimal slab of
  thickness $dx$, $dP/P=-\alpha C\,dx$, where $C$ is analyte concentration and $\alpha$ is a
  proportionality constant. Integration over path $b$ gives $\ln(P_0/P_T)=\alpha bC$ and
  $A=-\log_{10}(P_T/P_0)=\varepsilon bC$, where $A$ is decadic absorbance and $\varepsilon$ is
  molar absorptivity. Hence $P_T/P_0=10^{-\varepsilon bC}$. For $n$ noninteracting absorbing
  components, $A_{\text{mix}}=\sum_{i=1}^n\varepsilon_ibC_i$. These relations require negligible
  saturation, scattering, stray light, polychromaticity, and chemical transformation. They are
  limiting laws and need not remain linear at high concentration or when absorptivity depends on
  concentration.

  形式化的读法 / How the formalization reads the card:
  * $dP/P=-\alpha C\,dx$ 读作光程坐标 $x$ 上的常微分方程 $P'(x)=-\alpha C\,P(x)$
    （`Beer.attenuationLaw`），是显式假设；
  * 吸光度 $A=\varepsilon bC$ 直接复用共享 kernel 的 `ChemLean.Kernel.BeerLambertInterface`
    （`ChemLean.Kernel.Response`），本工件只补充由光强定义的十进制吸光度
    `Beer.decadicAbsorbance` 以及两者之间的定理；
  * $\ln 10$ 与以 10 为底之间的换底给出 $\varepsilon=\alpha/\ln 10$（`Beer.absorptivity`）。

  [English] Reading of the card in the formalization:
  * $dP/P=-\alpha C\,dx$ is read as the ordinary differential equation $P'(x)=-\alpha C\,P(x)$ in
    the path coordinate $x$ (`Beer.attenuationLaw`), an explicit hypothesis;
  * the absorbance $A=\varepsilon bC$ is reused from the shared kernel structure
    `ChemLean.Kernel.BeerLambertInterface` (`ChemLean.Kernel.Response`); the artifact only adds
    the decadic absorbance `Beer.decadicAbsorbance` defined from the beam powers and the theorems
    linking the two;
  * the change of base between $\ln$ and $\log_{10}$ gives $\varepsilon=\alpha/\ln 10$
    (`Beer.absorptivity`).

  模块布局 / Module layout:
  * `Definitions` — `transmittance`、`decadicAbsorbance`、`expBeam`、`attenuationLaw`、
    `absorptivity`、`interface`、`productBeam` 与适用范围示例的定义；
  * `Proofs.Attenuation` — 积分因子与中值定理：指数解、正性、两点的对数之比；
  * `Proofs.Absorbance` — 吸光度与透射比的代数、沿光程的积分（微积分基本定理）、
    kernel 接口的投影；
  * `Proofs.Mixtures` — 有限乘积的求导法则、透射比相乘、吸光度加和性、沿光程的可加性；
  * `Proofs.Limits` — 吸光系数随浓度变化的示例；
  * `Proofs.Checks` — 非空性与非平凡性检查；
  * `Statements` — 面向关系分析的公开定理接口，主定理 `beer_lambert_law`
    （primary declaration：`Beer.beer_lambert_law`）。

  [English] Module layout:
  * `Definitions` — the definitions `transmittance`, `decadicAbsorbance`, `expBeam`,
    `attenuationLaw`, `absorptivity`, `interface`, `productBeam` and the range-of-validity example;
  * `Proofs.Attenuation` — integrating factor and mean value theorem: exponential solution,
    positivity, logarithmic ratios between two points;
  * `Proofs.Absorbance` — algebra of absorbance and transmittance, integration along the path
    (fundamental theorem of calculus), projections of the kernel interface;
  * `Proofs.Mixtures` — product rule for finite products, multiplying transmittances, absorbance
    additivity, additivity along the path;
  * `Proofs.Limits` — the example of a concentration-dependent absorptivity;
  * `Proofs.Checks` — non-emptiness and non-triviality checks;
  * `Statements` — public theorem interface for relation analysis, with the main theorem
    `beer_lambert_law` (primary declaration: `Beer.beer_lambert_law`).
-/
import Statements
