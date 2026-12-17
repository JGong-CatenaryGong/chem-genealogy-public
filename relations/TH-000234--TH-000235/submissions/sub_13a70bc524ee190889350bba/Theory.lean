/-
  Entry module for the relation between TH-000234 (RIMCONF: Restriction of
  Intramolecular Motion by Accessible-Configuration Confinement) and
  TH-000235 (CISEAM: Conical-Intersection Seam Accessibility in a Compact
  Confined Domain).

  The result is the conditional composition proved in `Statements.lean` as
  `ChemRelation.Result`, under the explicit bridge recorded in
  `Definitions.lean` (`ChemRelation.SeamBridge`): the left-hand funnel is the
  CI seam, the left-hand free energy is the adiabatic gap, and the reactant
  reference is zero.  Helpers are in `Proofs.lean`; the accepted interface
  copies are in `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`.
  Concrete witnesses realizing both branches are in `ChemRelation.Witness`.

  本文件是 TH-000234（RIMCONF）与 TH-000235（CISEAM）关系的入口模块。形式
  结果为由 `Statements.lean` 中 `ChemRelation.Result` 证明的条件组合；显式桥
  记录在 `Definitions.lean`（`ChemRelation.SeamBridge`）：左侧漏斗为 CI 缝、
  左侧自由能为绝热能隙、反应物参考取零。辅助引理在 `Proofs.lean`；双方
  接口副本位于 `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`；
  实现两个分支的具体见证位于 `ChemRelation.Witness`。
-/
import Proofs
import Statements
