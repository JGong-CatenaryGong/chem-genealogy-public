/-
  Entry module for the relation between TH-000253 (AIEDYN: Nonadiabatic
  Crossing and Funnel Dynamics) and TH-000010 (RACI: Restricted Access to
  Conical Intersection Mechanism).

  The result is the conditional composition proved in `Statements.lean` as
  `ChemRelation.Result`, under the explicit rate bridge recorded in
  `Definitions.lean` (`ChemRelation.RateBridge`): at the two states, the RACI
  nonradiative rate equals the AIEDYN effective funnel hazard, and the shared
  RACI parameters are positive.  AIEDYN's aggregation inequality
  `k_f,agg < k_f,sol` is turned by the bridge into
  `k_nr(Bagg) < k_nr(Bsol)`; RACI's bidirectional criterion derives the strict
  barrier increase `B_sol < B_agg`; RACI's main theorem gives
  `Φ_sol < Φ_agg`.  The aggregation criteria `ν_agg < ν_sol` and
  `B_sol < B_agg` are equivalent under the bridge.  The bridge is satisfiable
  and admits the canonical construction `ChemRelation.canonicalRateBridge`
  (see `Proofs.lean`).  Helper lemmas are in `Proofs.lean`; the accepted
  interface copies are in `Proofs/LeftInterface.lean` and
  `Proofs/RightInterface.lean`.  The concrete non-vacuity witness is
  `ChemRelation.Witness.witness_Result`.

  本文件是 TH-000253（AIEDYN）与 TH-000010（RACI）关系的入口模块。形式结果为
  `Statements.lean` 中 `ChemRelation.Result` 证明的条件组合；显式速率桥记录在
  `Definitions.lean`（`ChemRelation.RateBridge`）：两物态上 RACI 非辐射速率等于
  AIEDYN 有效漏斗风险率，且 RACI 共享参数为正。AIEDYN 的聚集不等式
  `k_f,agg < k_f,sol` 经桥变成 `k_nr(Bagg) < k_nr(Bsol)`；RACI 双向判据推出严格
  势垒升高 `B_sol < B_agg`；RACI 主定理给出 `Φ_sol < Φ_agg`。在桥下两条聚集
  判据 `ν_agg < ν_sol` 与 `B_sol < B_agg` 等价。桥可满足，并有典范构造
  `ChemRelation.canonicalRateBridge`（见 `Proofs.lean`）。辅助引理在 `Proofs.lean`；
  双方接口副本位于 `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`；
  具体非空见证为 `ChemRelation.Witness.witness_Result`。
-/
import Statements
