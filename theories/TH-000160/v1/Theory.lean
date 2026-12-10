/-
TH-000160 (VIR) — 齐次势的 Virial 定理：入口模块 / entry module.

Layers / 分层:
* `Definitions` — 齐次性 `IsHomogeneous`、归一化权重 `StateWeights`、权重平均
  `meanValue`、平均动能 `kineticEnergy`、平均势能 `potentialEnergy`、总能量
  `totalEnergy`、标度路径 `scaledPosition` / `scaledSpeed`、标度剖面
  `virialProfile` 以及驻定性/变分极小性谓词。
* `Statements` — 每个卡片条款一个定理：齐次性推论、动/势能标度律、
  剖面导数、`2⟨T⟩ = n⟨V⟩`、库仑与谐振能量分配、常数平移破坏齐次性。
* `Proofs` — 汇总定理 `VIR.virial_theorem` 与具体模型实例、非平凡性检查。

The model is a finite-ensemble (discretized) representation of the expectation
values of an exact stationary eigenstate; continuum integrals, self-adjoint
operator theory and time-dependent potentials are outside the scope of these
statements. 工件只覆盖有限系综离散化的期望值模型；连续积分、自伴算子理论与
含时势不在陈述范围内。
-/
import Definitions
import Statements
import Proofs
