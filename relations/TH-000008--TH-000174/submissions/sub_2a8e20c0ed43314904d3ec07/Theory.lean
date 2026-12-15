/-
Entry module for the LZ ↔ HEN relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000008 v3 (Landau–Zener).
* `Proofs/RightInterface.lean` — read-only copy of TH-000174 v1 (hydrogenic
  Coulomb spectrum and radial wavefunctions).
* `Definitions.lean` — bridge vocabulary: the hydrogenic two-level gap
  `hydrogenicGap`, its value along a linear charge ramp `rampedGap`, the slope
  coefficients `gapAmplitude`, `slopeScale`, `instantaneousSlope`,
  `effectiveSlope`, the composition `HydrogenicSweep.model` and the bridge
  premise `bridgePremise`.
* `Statements.lean` — the individual relation statements, the exclusion point
  and the concrete witness, assembled into `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries and the audit trail.

本包给出 TH-000008（Landau–Zener 跃迁）与 TH-000174（类氢 Coulomb 能谱）之间的
条件组合关系：类氢二能级能隙沿电荷线性扫掠是二次函数，LZ 的线性扫掠范式只能作为
一阶线性化嵌入；在该桥前提下给出 LZ 指数的类氢表达式，并证明退化交叉处桥模型不存在。
-/
import Proofs