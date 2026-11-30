/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的定义层。

Theory Card 的中文表述：

  「恒温恒压理想溶液中，任一组元 $i$ 均满足 $\mu_i=\mu_i^*+RT\ln x_i$，其中
  $x_i\ge0$ 且 $\sum_i x_i=1$。若蒸气理想，化学平衡给出 $p_i=x_i p_i^*$。由纯组元
  形成溶液时，$\Delta_{mix}H=0$、$\Delta_{mix}S=-R\sum_i n_i\ln x_i\ge0$、
  $\Delta_{mix}G=RT\sum_i n_i\ln x_i\le0$，并约定 $0\ln0=0$。」

本文件只把 Card 点名的物理量写成 Lean 定义：

* `Parameters`           —— 恒温恒压体系参数（$R$、$T$、$p$ 为实数，不附加条件）；
* `MoleFractions n`      —— 摩尔分数向量 $x_i\ge0$、$\sum_i x_i=1$；
* `chemPotentialIdeal`   —— 理想溶液组元化学势 $\mu_i=\mu_i^*+RT\ln x_i$；
* `chemPotentialVaporIdeal` —— 理想蒸气组元化学势 $\mu_i^{\mathrm{vap}}=\mu_i^{\circ}+RT\ln p_i$；
* `RaoultLaw`            —— Raoult 定律关系 $p_i=x_i p_i^*$；
* `totalAmount`          —— 总物质的量 $N=\sum_i n_i$；
* `deltaMixEntropy` / `deltaMixGibbs` / `deltaMixEnthalpy`
                         —— 三个混合量，按 Card 的字面公式书写。

关于 $0\ln0=0$ 的约定：mathlib 中 `Real.log 0 = 0`（`Real.log_zero`），故
`n_i = 0` 的加项 `n_i * Real.log (n_i / N)` 自动为 $0$，无需额外假设。

混合焓按热力学恒等式 $H = G + TS$ 写成 $\Delta_{mix}H=\Delta_{mix}G+T\,\Delta_{mix}S$
（见 `deltaMixEnthalpy`）；它不是 Card 之外的物理前提，而是混合量之间的恒等定义。

不引入任何 Card 之外的前提，也不断言任何额外的物理结论。
-/
import Mathlib

namespace Raoult

noncomputable section

/-- 恒温恒压理想溶液体系的参数。

* `R` —— 气体常数 $R$；
* `T` —— 绝对温度 $T$；
* `p` —— 总压 $p$。

三者均取实数值并处在同一套固定单位制下；Card 说「恒温恒压」，故 $T$ 与 $p$ 是
固定环境的组成部分。Card 没有给出任何数值或符号约束，因此这里不附加
正性字段；各定理在需要 $R>0$、$T>0$ 的地方把它们作为**显式假设**给出。 -/
structure Parameters where
  /-- 气体常数 $R$。 -/
  R : ℝ
  /-- 绝对温度 $T$。 -/
  T : ℝ
  /-- 总压 $p$。 -/
  p : ℝ

/-- 摩尔分数向量：$x_i\ge 0$ 且 $\sum_i x_i = 1$（Card 对组成的约束）。 -/
structure MoleFractions (n : ℕ) where
  /-- 各组元的摩尔分数 $x_i$。 -/
  x : Fin n → ℝ
  /-- 非负性 $x_i \ge 0$。 -/
  nonneg : ∀ i, 0 ≤ x i
  /-- 归一化 $\sum_i x_i = 1$。 -/
  sum_one : ∑ i, x i = 1

/-- 理想溶液中组元 $i$ 的化学势（单点形式）
$\mu_i = \mu_i^* + RT\ln x_i$。 -/
def chemPotentialIdealAt (sys : Parameters) (muStar_i x_i : ℝ) : ℝ :=
  muStar_i + sys.R * sys.T * Real.log x_i

/-- 理想蒸气中组元的化学势（单点形式）
$\mu_i^{\mathrm{vap}} = \mu_i^{\circ} + RT\ln p_i$。 -/
def chemPotentialVaporIdealAt (sys : Parameters) (mu0_i p_i : ℝ) : ℝ :=
  mu0_i + sys.R * sys.T * Real.log p_i

/-- 理想溶液的组元化学势族 $\mu_i=\mu_i^*+RT\ln x_i$。 -/
def chemPotentialIdeal (sys : Parameters) {n : ℕ} (muStar x : Fin n → ℝ) (i : Fin n) : ℝ :=
  chemPotentialIdealAt sys (muStar i) (x i)

/-- 理想蒸气的组元化学势族 $\mu_i^{\mathrm{vap}}=\mu_i^{\circ}+RT\ln p_i$。 -/
def chemPotentialVaporIdeal (sys : Parameters) {n : ℕ} (mu0 p : Fin n → ℝ) (i : Fin n) : ℝ :=
  chemPotentialVaporIdealAt sys (mu0 i) (p i)

/-- Raoult 定律：$p_i = x_i\, p_i^*$。 -/
def RaoultLaw {n : ℕ} (p pStar x : Fin n → ℝ) : Prop :=
  ∀ i, p i = x i * pStar i

/-- 总物质的量 $N = \sum_i n_i$。 -/
def totalAmount {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, a i

/-- 摩尔分数 $x_i = n_i / N$（作为 `a` 与 `N` 的函数）。 -/
def moleFraction {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (i : Fin n) : ℝ := a i / N

/-- 三个混合量共用的对数和项 $S(a) = \sum_i n_i \ln x_i$，其中 $x_i = n_i / N$。

按 Card 约定 $0\ln0=0$：`a i = 0` 的加项自动为 $0$（因为此时 `Real.log (0/N)` 前
乘以 $0$；而 `Real.log 0 = 0`）。 -/
def mixLogSum {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ i, a i * Real.log (moleFraction a (totalAmount a) i)

/-- 混合熵 $\Delta_{mix} S = -R \sum_i n_i \ln x_i$。 -/
def deltaMixEntropy (sys : Parameters) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  -sys.R * mixLogSum a

/-- 混合 Gibbs 自由能 $\Delta_{mix} G = RT \sum_i n_i \ln x_i$。 -/
def deltaMixGibbs (sys : Parameters) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  sys.R * sys.T * mixLogSum a

/-- 混合焓 $\Delta_{mix} H = \Delta_{mix} G + T\,\Delta_{mix} S$。

这是热力学恒等式 $H = G + TS$ 对混合量的直接套用：$\Delta_{mix}H$ 不引入任何
新的物理前提，只是 $G$ 与 $S$ 两个混合量的固定组合。对理想溶液它等于 $0$
（主定理 `mixing_enthalpy_zero`）。 -/
def deltaMixEnthalpy (sys : Parameters) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  deltaMixGibbs sys a + sys.T * deltaMixEntropy sys a

end

end Raoult
