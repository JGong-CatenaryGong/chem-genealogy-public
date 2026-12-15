/-
  Entry module for the relation between TH-000025 (Einstein A/B
  detailed-balance relation) and TH-000100 (Strickler–Berg integrated
  absorption–emission relation).

  The formal relation is a conditional composition proved in
  `Statements.lean` as `ChemRelation.Result`, with bridge lemmas in
  `Proofs.lean`.  The interface copies of the two accepted artifacts are in
  `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`.

  TH-000025 与 TH-000100 关系的入口模块。形式关系是由 `Statements.lean` 中的
  `ChemRelation.Result` 证明的条件组合，桥接引理见 `Proofs.lean`；两个已接受工件
  的接口副本分别位于 `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`。
-/
import Proofs
import Statements
