/-
TH-000095 (G2) — 光子统计与非经典反聚束：入口模块 / entry module.

分层 / Layers:
* `Definitions` — 光子数矩 `PhotonMoments`、零延迟二阶相干度 `PhotonMoments.g2`、
  光子数概率分布 `PhotonNumberDistribution`（含 `mean`、`factorialSecond`、`g2`）、
  相干态 `coherentState`（Poisson）、热态 `thermalState`（Bose–Einstein/几何）、
  Fock 态 `fockState`，以及经典光强混合 `ClassicalMixture`（`mean`、`secondMoment`、
  `g2`）与其衰减作用 `ClassicalMixture.attenuate`。
  Photon-number moments, the zero-delay second-order coherence, photon-number
  distributions (coherent/Poisson, thermal/Bose–Einstein, Fock), and the classical
  intensity mixture with its attenuation action.
* `Statements` — 卡片每一款对应一条定理：Poisson 与几何级数的阶乘矩引理；相干态
  $g^{(2)}(0)=1$、热态 $g^{(2)}(0)=2$、Fock 态 $g^{(2)}(0)=1-1/n$；经典 Cauchy–Schwarz
  下界 $g^{(2)}(0)\ge1$；探测损耗下经典 $g^{(2)}(0)$ 不变；$g^{(2)}(0)<1$ 排除经典实现。
  One theorem per card clause, including the factorial-moment series lemmas for the
  Poisson and geometric laws.
* `Proofs` — 三个汇总主定理（三族态判别、经典下界与非经典判据、损耗不变性）以及
  单分量/两分量/任意 $A>1$ 的锐性检查与 $n=2$ Fock 态的非经典性实例。
  The three assembled main theorems plus the sharpness checks.

模型边界 / Scope: 工件只建模单模、零延迟（$t=0$）、理想探测的光子数统计；$g^{(2)}(\tau)$
的时间依赖、多模/空间自由度、非理想探测器暗计数与量子效率以外的损耗机制，以及从
量子电动力学推出计数分布（Glauber 理论）的步骤不在陈述范围内（见 `report.json` 的
`premise_gaps`）。The artifact models single-mode, zero-delay ($t=0$), ideal-detection
photon statistics only; the time dependence of $g^{(2)}(\tau)$, multimode/spatial degrees
of freedom, detector imperfections beyond linear loss, and the derivation of the counting
distributions from QED (Glauber theory) are outside the scope.
-/
import Definitions
import Statements
import Proofs
