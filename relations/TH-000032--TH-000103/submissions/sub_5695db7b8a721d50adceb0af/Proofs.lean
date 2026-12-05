/-
  ChemRelation — Proofs.lean (proof aggregation module / 证明汇总模块).

  主声明 `ChemRelation.Result` 的证明在 `Statements.lean`；共享分数分解模式及其序代数
  引理在 `Definitions.lean`；双方接口副本在 `Proofs/LeftInterface.lean` 与
  `Proofs/RightInterface.lean`。本模块只做聚合，不新增数学内容。

  The proof of the main declaration `ChemRelation.Result` lives in
  `Statements.lean`; the shared fractional-decomposition pattern and its
  order-algebraic lemmas live in `Definitions.lean`; the two endpoint interface
  copies live in `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`.
  This module only aggregates and adds no mathematical content.
-/
import Statements
