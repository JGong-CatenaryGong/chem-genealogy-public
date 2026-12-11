/-
  Relation artifact — TH-000010 (RACI) × TH-000035 (QuantumYield), entry module.

  关系工件 —— TH-000010（锥形交叉受限可达机制）× TH-000035（量子产率），入口模块。

  【中文】本包在“右侧有限并联一阶衰变网络中，指定通道读作左侧辐射通道、其余通道合并读作
  左侧非辐射通道”的候选空间内，证明左侧锥形交叉受限可达机制与右侧量子产率守恒理论之间的
  结果等价与条件组合关系：桥前提 `ChemRelation.bridgePremise` 下，左侧量子产额
  `RACI.quantumYield kr knr` 与右侧辐射通道产率 `QuantumYield.quantumYield N i₀` 取同一数值；
  右侧主定理 `QuantumYield.sum_quantumYield_eq_one` 给出左侧的双通道分解恒等式；左侧主定理
  `RACI.raci_mechanism` 经桥前提运输成右侧通道产率的严格比较；两侧合起来给出“辐射通道产率的
  严格比较 ⇔ 其余通道产率之和的反向严格比较”。相容性边界是 $A_{nr}=0$ 的闭通道情形
  （`ChemRelation.closed_channel_boundary`），排除点是桥前提失效的三通道网络
  （`ChemRelation.three_channel_not_bridged`）。主声明为 `ChemRelation.Result`。

  [English] Within the candidate space “a finite parallel first-order decay network of the right
  endpoint in which one distinguished channel is read as the left radiative channel and the
  remaining channels are lumped into the left nonradiative channel”, this package proves a result
  equivalence and a conditional composition between the left restricted-access-to-conical-
  intersection mechanism and the right quantum-yield conservation theory: under the bridge premise
  `ChemRelation.bridgePremise` the left quantum yield `RACI.quantumYield kr knr` and the right
  radiative channel yield `QuantumYield.quantumYield N i₀` take the same value; the right main
  theorem `QuantumYield.sum_quantumYield_eq_one` yields the left two-channel decomposition
  identity; the left main theorem `RACI.raci_mechanism` is transported through the bridge premise
  into a strict comparison of right-hand channel yields; together the two sides give “strict
  comparison of the radiative channel yield ⇔ reversed strict comparison of the sum of the
  remaining channel yields”. The compatibility boundary is the closed-channel case $A_{nr}=0$
  (`ChemRelation.closed_channel_boundary`) and the exclusion point is a three-channel network
  violating the bridge premise (`ChemRelation.three_channel_not_bridged`). The main declaration is
  `ChemRelation.Result`.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` / `Proofs.RightInterface` — verbatim interface copies of the two
    accepted endpoints (`RACI` / `QuantumYield`);
  * `Definitions` — the symbol map, the explicit bridge premise `ChemRelation.bridgePremise` and
    the concrete networks of the candidate space;
  * `Proofs` — the technical lemmas;
  * `Statements` — `ChemRelation.Result`, the compatibility-boundary and exclusion lemmas and the
    concrete witnesses.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
