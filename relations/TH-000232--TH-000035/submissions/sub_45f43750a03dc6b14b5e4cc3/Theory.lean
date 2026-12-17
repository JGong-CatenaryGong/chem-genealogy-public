/-
  Entry module for the relation between TH-000232 (Photon-Counting Quantum Yield
  of a Single Prompt Emitting State) and TH-000035 (Quantum Yield).

  [English] The bridge layer `Definitions` decodes the left `(kr, knr)` pair as
  the right two-channel network `ChemRelation.twoChannelNetwork` with channel
  rates `(kr, knr)` (channel `0` radiative, channel `1` the lumped nonradiative
  channel), and states the bridge premises `ChemRelation.bridgePremise` and
  `ChemRelation.bridgePremiseLumping`.  The proof layer `Proofs` proves the
  general lumping identity `ChemRelation.lumping_yield`, the complement identity
  `ChemRelation.complement_lumping`, the photon-count bridge
  `ChemRelation.photonCount_eq_N0_mul_yield` and the main result
  `ChemRelation.result`.  `Statements` exposes the main declaration
  `ChemRelation.Result`, the compatibility/exclusion boundaries
  (`ChemRelation.closedChannel`, `ChemRelation.closedChannel_not_in_left_image`),
  and the concrete witnesses under `ChemRelation.Witness`.

  [中文] 桥接层 `Definitions` 把左工件的 `(kr, knr)` 解码为右两通道网络
  `ChemRelation.twoChannelNetwork`（通道 `0` 为辐射通道，通道 `1` 为合并的非辐射
  通道），并陈述桥前提 `ChemRelation.bridgePremise` 与
  `ChemRelation.bridgePremiseLumping`。证明层 `Proofs` 证明一般合并恒等式
  `ChemRelation.lumping_yield`、余量恒等式 `ChemRelation.complement_lumping`、光子数
  桥 `ChemRelation.photonCount_eq_N0_mul_yield` 与主结果
  `ChemRelation.result`。`Statements` 暴露主声明 `ChemRelation.Result`、相容性与
  排除边界（`ChemRelation.closedChannel`、
  `ChemRelation.closedChannel_not_in_left_image`）以及 `ChemRelation.Witness` 下的
  具体见证。

  Main declaration: `ChemRelation.Result`.
-/
import Statements
