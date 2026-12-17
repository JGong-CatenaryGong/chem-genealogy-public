/-
  Entry module for the relation between TH-000234 (RIMCONF: Restriction of
  Intramolecular Motion by Accessible-Configuration Confinement) and
  TH-000010 (RACI: Restricted Access to Conical Intersection Mechanism).

  The result is the conditional composition proved in `Statements.lean` as
  `ChemRelation.Result`, under the explicit bridge recorded in
  `Definitions.lean` (`ChemRelation.AccessBridge`): the left finite barrier is
  the right access barrier, the left Arrhenius parameters are the RACI shared
  parameters, and the strict barrier increase `B_sol < B_agg` is an explicit
  bridge hypothesis.  Helpers are in `Proofs.lean`; the accepted interface
  copies are in `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`.
  The concrete non-vacuity witness is `ChemRelation.Witness.witness_Result`.

  本文件是 TH-000234（RIMCONF）与 TH-000010（RACI）关系的入口模块。形式
  结果为由 `Statements.lean` 中 `ChemRelation.Result` 证明的条件组合；显式桥
  记录在 `Definitions.lean`（`ChemRelation.AccessBridge`）：左侧有限势垒为
  右侧可达势垒，左侧 Arrhenius 参数为 RACI 共享参数，严格势垒升高
  `B_sol < B_agg` 是显式桥前提。辅助引理在 `Proofs.lean`；双方接口副本位于
  `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`；具体非空见证
  为 `ChemRelation.Witness.witness_Result`。
-/
import Proofs
import Statements
