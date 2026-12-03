import Statements

/-!
# 能隙定律（经典强耦合 / Marcus 极限）
# Energy Gap Law (Classical Strong-Coupling / Marcus Limit)

理论卡 `TH-000026`（version 3）· kernel `kernel-1.0.0` ·
工具链 `leanprover/lean4:v4.36.0` · Mathlib `v4.36.0`

【中文】本工件把能隙律形式化为一个可机械检查、可供关系分析使用的 Lean 4 包。

**卡片内容。** 对无辐射过程，设前因子 $A>0$、重组能 $\\lambda>0$、Boltzmann 常数
$k_B>0$、温度 $T>0$、能量隙 $x$，速率为
$$k(x)=A\\exp\\!\\left(-\\frac{B(x)}{k_B T}\\right),\\qquad
B(x)=\\frac{(\\lambda-x)^2}{4\\lambda}.$$
因此 $\\ln k(x)=\\ln A-B(x)/(k_B T)$。卡片采用与类 Marcus 无辐射表述相同的抛物线势垒与
指数前因子模型，不声称这是所有无辐射过程的普遍速率律。卡片描述进一步指出：在抛物线近似下，
速率在无活化区附近达到极大，并在能隙过小或过大时下降。

**模块布局。**
* `Definitions`：抛物线势垒 `EnergyGapLaw.barrier`、参数接口
  `EnergyGapLaw.EnergyGapInterface`、速率 `EnergyGapLaw.EnergyGapInterface.rate`、对数右端
  `EnergyGapLaw.EnergyGapInterface.logRate`，以及 kernel `RateLaw` 接口
  `EnergyGapLaw.EnergyGapInterface.toRateLaw`。
* `Proofs.Barrier`：$B(x)\\ge 0$、$B(x)=0\\iff x=\\lambda$、$B(\\lambda-d)=B(\\lambda+d)$、
  在 $(-\\infty,\\lambda]$ 严格递减与在 $[\\lambda,\\infty)$ 严格递增。
* `Proofs.Rate`：$k(x)>0$、$k(\\lambda)=A$、$k(x)\\le A$ 及等号条件、对数恒等式
  $\\ln k(x)=\\ln A-B(x)/(k_B T)$、对称性、以及 $k$ 在两侧的严格单调性。
* `Proofs.Checks`：具体数值见证与 $\\lambda>0$ 的必要性检查。
* `Proofs`：证明模块的汇总。
* `Statements`：主定理 `EnergyGapLaw.energyGapLaw`、其解包形式
  `EnergyGapLaw.energyGapLaw_explicit`、单位参数实例 `EnergyGapLaw.energyGapLaw_unit`，
  以及 kernel `RateLaw` 接口定理。

**范围说明。** 主定理只使用卡片显式假设 $A>0$、$\\lambda>0$、$k_B>0$、$T>0$ 与速率公式；
不引入卡片之外的物理桥前提，因此 `report.json.premise_gaps` 为空。形式化不声称能隙律适用于
所有无辐射过程，只分析卡片给出的抛物线强耦合模型。

[English] This artifact formalizes the energy-gap law as a machine-checkable Lean 4 package
usable for relation analysis.

**Card content.** For a nonradiative process with prefactor $A>0$, reorganization energy
$\\lambda>0$, Boltzmann constant $k_B>0$, temperature $T>0$ and energy gap $x$, the rate is
$$k(x)=A\\exp\\!\\left(-\\frac{B(x)}{k_B T}\\right),\\qquad
B(x)=\\frac{(\\lambda-x)^2}{4\\lambda}.$$
Consequently $\\ln k(x)=\\ln A-B(x)/(k_B T)$. The card assumes the same parabolic barrier and
exponential prefactor model as the Marcus-type nonradiative formulation and does not claim a
universal rate law for all radiationless processes. The card description further states that,
under the parabolic approximation, the rate reaches a maximum near the activation-free region and
decreases when the gap is either too small or too large.

**Module layout.**
* `Definitions`: the parabolic barrier `EnergyGapLaw.barrier`, the parameter interface
  `EnergyGapLaw.EnergyGapInterface`, the rate `EnergyGapLaw.EnergyGapInterface.rate`, the
  logarithmic right-hand side `EnergyGapLaw.EnergyGapInterface.logRate`, and the kernel `RateLaw`
  interface `EnergyGapLaw.EnergyGapInterface.toRateLaw`.
* `Proofs.Barrier`: $B(x)\\ge 0$, $B(x)=0\\iff x=\\lambda$,
  $B(\\lambda-d)=B(\\lambda+d)$, strict decrease on $(-\\infty,\\lambda]$ and strict increase on
  $[\\lambda,\\infty)$.
* `Proofs.Rate`: $k(x)>0$, $k(\\lambda)=A$, $k(x)\\le A$ and the equality condition, the
  logarithmic identity $\\ln k(x)=\\ln A-B(x)/(k_B T)$, symmetry, and strict monotonicity of $k$ on
  both sides.
* `Proofs.Checks`: concrete numeric witnesses and a check of the necessity of $\\lambda>0$.
* `Proofs`: aggregator of the proof modules.
* `Statements`: the primary theorem `EnergyGapLaw.energyGapLaw`, its unpacked form
  `EnergyGapLaw.energyGapLaw_explicit`, the unit-parameter instance
  `EnergyGapLaw.energyGapLaw_unit`, and kernel `RateLaw` interface theorems.

**Scope note.** The primary theorem uses only the card's explicit hypotheses $A>0$,
$\\lambda>0$, $k_B>0$, $T>0$ and the rate formula; it introduces no physical bridge premise beyond
the card, so `report.json.premise_gaps` is empty. The formalization does not claim that the
energy-gap law applies to all radiationless processes; it analyzes only the parabolic
strong-coupling model stated on the card.
-/
