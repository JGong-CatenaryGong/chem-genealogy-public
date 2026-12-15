/-
Entry module for the FCPOIS ↔ SB relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000087 v3 (Franck–Condon factors and the
  Huang–Rhys Poisson distribution).
* `Proofs/RightInterface.lean` — read-only copy of TH-000100 v3 (Strickler–Berg integrated
  absorption–emission relation).
* `Definitions.lean` — bridge vocabulary: the normalised Franck–Condon weights `fcBandWeight`, the
  cube-weighted total `fcCubeTotal`, the emission shape `fcShape`, the per-component band integral
  `fcBandEps`, the composed rate `fcBandRate`, the wavenumber ladder `fcLineWavenumber`, and the
  bridge premise `FCBandBridge`.
* `Statements.lean` — the relation statements S1–S7 and the main declaration
  `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries and the `#print axioms` audit trail.

本包给出 TH-000087（Franck–Condon 因子与 Huang–Rhys Poisson 分布）与 TH-000100
（Strickler–Berg 积分吸收-发射关系）之间的**条件组合**关系：把左理论的 Poisson Franck–Condon
权重同时放进右理论的发射谱形与带积分后，右理论的带速率公式精确等于其单线速率之和；`S = 0` 时
退化为单线速率；带质心与带宽分别由 `S ω̃` 与 `S ω̃²` 给出；而右理论原有的均匀谱形
`SB.constMomentShape` 与 FC 加权的带积分组合会系统性低估，故"振动包络平坦"是实质性限制。
-/
import Proofs
