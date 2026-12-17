import Statements

/-!
# 关系工件：TH-000254 ↔ TH-000035 / Relation artifact

【中文】本工件分析“晶型与无定形形态的机制选择”（左端 TH-000254，版本 1）与“量子产率”（右端
TH-000035，版本 3）在声明候选空间内的形式化关系。主声明为 `ChemRelation.Result`。

结论摘要：
* 左端发光产额 `AIEMORPH.phi` 以速率对 `(k_r, k_nr)` 定义；右端 `QuantumYield.quantumYield`
  以有限并联一阶网络的通道速率定义。把左端速率对实现为两通道网络（通道 `0` 辐射、通道 `1`
  非辐射）时，两侧产额逐点相同（`ChemRelation.phi_twoChannel_zero`）；反向地，右端任一网络指定
  通道 `r` 的产额等于左端把其余通道总速率 `totalRate N - rate r` 作为 `k_nr` 时的产额
  （`ChemRelation.phi_coarseGrain`）。
* 在显式对齐桥 BR3（`ChemRelation.RateAlignment`：`k_r = N.rate r` 且
  `k_nr = totalRate N - N.rate r`）下，左端跨环境响应等于右端两指定通道量子产额之差，左端判别式
  符号判据（`AIEMORPH.response_sign_criterion` / `AIEMORPH.discriminant_sign_criterion`）平移为
  右端产额差的符号判据；右端守恒定理 `QuantumYield.quantum_yield_theorem` 在两通道实例上给出
  互补恒等式 `Φ + k_nr/(k_r + k_nr) = 1`（`ChemRelation.Result`、
  `ChemRelation.discriminant_transfer`）。
* 因此，在候选空间内认证的是**两通道/粗粒化产额模型层面的模型内等价与结果转移**，不是两套完整理论
  等价，也不是两侧主结果（左端跨环境符号判据 vs. 右端 `n` 通道守恒）的结果等价。
* 桥前提失效或候选空间外，两侧可区分：取左端速率对 `(1,1)` 而右端网络 `(1,3)` 时对齐桥失效且
  产额分别为 `1/2` 与 `1/4`（`ChemRelation.bridge_failure_distinguishable`）；三通道网络 `(1,2,3)`
  的两个非辐射通道产额 `1/3` 与 `1/2` 在左端粗粒化后只剩总非辐射速率，右端保留更细信息
  （`ChemRelation.finer_resolution`）；右端守恒还在零辐射通道上成立，而左端符号判据要求 `k_r>0`
  （`ChemRelation.zero_radiative_conservation`）。

[English] This artifact analyzes the relation between "Polymorph and Amorphous Morphology Mechanism
Selection" (left TH-000254, version 1) and "Quantum Yield" (right TH-000035, version 3) inside the
declared candidate space. The main declaration is `ChemRelation.Result`.

Summary of the conclusion:
* The left emission yield `AIEMORPH.phi` is defined by the rate pair `(k_r, k_nr)`; the right
  `QuantumYield.quantumYield` is defined by the channel rates of a finite parallel first-order
  network. Realizing the left rate pair as a two-channel network (channel `0` radiative, channel `1`
  nonradiative) makes the two yields pointwise equal (`ChemRelation.phi_twoChannel_zero`); conversely,
  the yield of a designated channel `r` of any right network equals the left yield with
  `k_nr` set to the total rate of the remaining channels, `totalRate N - rate r`
  (`ChemRelation.phi_coarseGrain`).
* Under the explicit alignment bridge BR3 (`ChemRelation.RateAlignment`:
  `k_r = N.rate r` and `k_nr = totalRate N - N.rate r`), the left cross-environment response equals
  the difference of two right designated-channel quantum yields, and the left discriminant sign
  criterion (`AIEMORPH.response_sign_criterion` / `AIEMORPH.discriminant_sign_criterion`) translates
  into a sign criterion for the difference of the right yields; the right conservation theorem
  `QuantumYield.quantum_yield_theorem` on the two-channel instance gives the complement identity
  `Φ + k_nr/(k_r + k_nr) = 1` (`ChemRelation.Result`, `ChemRelation.discriminant_transfer`).
* Hence what is certified inside the candidate space is a **model-level equivalence and result
  transfer on the two-channel/coarse-grained yield model**, not equivalence of the two full theories,
  and not result equivalence of the two main results (the left cross-environment sign criterion vs.
  the right `n`-channel conservation).
* Outside the bridge or the candidate space the two sides are distinguishable: with left rate pair
  `(1,1)` and right network `(1,3)` the alignment bridge fails and the yields are `1/2` and `1/4`
  (`ChemRelation.bridge_failure_distinguishable`); in the three-channel network `(1,2,3)` the two
  nonradiative channels have distinct yields `1/3` and `1/2` that the left coarse-graining only sees
  through their total rate while the right retains the finer information
  (`ChemRelation.finer_resolution`); the right conservation also holds on a zero-radiative channel
  whereas the left sign criterion requires `k_r>0` (`ChemRelation.zero_radiative_conservation`).
-/
