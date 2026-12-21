/-
  ChemLean.CHRATIO — Curtin–Hammett fast-equilibrium product-ratio law
  Theory card TH-000268, version 1; discipline v2.

  【中文】本工件把卡片形式化为“维持预均衡的双反应物—双产物一级动力学模型”。
  复用 kernel 的 `PreEquilibriumApprox` 表示 $q_{AB},q_{BA}>0$ 与
  $K_{AB}=q_{AB}/q_{BA}$，复用 `ConcentrationTrajectory` 表示共用
  $\mathrm{mol/L}$ 单位的浓度轨迹。主声明
  `ChemLean.CHRATIO.curtin_hammett_product_ratio` 以完全显式字段给出：在维持预均衡、
  两条一级不可逆产物通道与零产物初值下，$t\ge0$ 且 $[P_A](t)>0$ 时
  $$\frac{[P_B](t)}{[P_A](t)}=\frac{k_B}{k_A}K_{AB}.$$
  证明先把瞬时速率成比例，再对 $[P_B]-((k_B/k_A)K_{AB})[P_A]$ 使用区间零导数均值定理。
  具体见证取 $K_{AB}=1/10$、$(k_B/k_A)=100$，在 $t=1$ 时少数布居的 $B$ 产生
  $10$ 倍于 $A$ 的产物。

  边界：卡片只给定定性快速平衡极限，没有给出有限互变速率下的定量尺度分离或误差界；
  本工件因此证明维持预均衡假设下的极限分支律，而不声称任意互变速率下的精确恒等式。
  从瞬时速率比例推出累积比例所需的非负时间 `HasDerivAt` 正则性也是显式假设，并在
  `report.json` 中登记为条件性前提缺口。不建模额外通道、产物逆反应或产物热力学平衡。

  [English] This artifact formalizes the card as a maintained-pre-equilibrium
  two-reactant/two-product first-order kinetic model. It reuses the kernel
  `PreEquilibriumApprox` for $q_{AB},q_{BA}>0$ and $K_{AB}=q_{AB}/q_{BA}$, and
  `ConcentrationTrajectory` for concentration trajectories in the common
  $\mathrm{mol/L}$ unit. The primary declaration
  `ChemLean.CHRATIO.curtin_hammett_product_ratio` uses fully explicit fields:
  under maintained pre-equilibrium, two first-order irreversible product channels,
  and zero initial product concentrations, for $t\ge0$ with $[P_A](t)>0$,
  $$\frac{[P_B](t)}{[P_A](t)}=\frac{k_B}{k_A}K_{AB}.$$
  The proof first makes the instantaneous rates proportional, then applies the
  interval zero-derivative mean-value theorem to
  $[P_B]-((k_B/k_A)K_{AB})[P_A]$. A concrete witness takes $K_{AB}=1/10$ and
  $k_B/k_A=100$, so at $t=1$ the less populated $B$ forms ten times as much product
  as $A$.

  Boundary: the card gives only a qualitative fast-equilibrium limit, without a
  quantitative scale separation or error bound at finite interconversion rates.
  This artifact therefore proves the limiting branching law under maintained
  pre-equilibrium, not an exact identity at arbitrary interconversion rates. The
  `HasDerivAt` regularity at nonnegative times needed to pass from instantaneous
  proportionality to accumulated amounts is also an explicit hypothesis and is recorded as a
  conditional premise gap in `report.json`. Additional channels, product reverse
  reactions, and product thermodynamic equilibrium are not modeled.
-/

import Statements
