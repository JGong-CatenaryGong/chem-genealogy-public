/-
  ChemRelation — proof aggregation module.

  The main declaration `ChemRelation.Result` is proved in `Statements.lean`.
  The two endpoint interface copies live in `Proofs/LeftInterface.lean` and
  `Proofs/RightInterface.lean`; the bridge premises and the symbol mapping live
  in `Definitions.lean`.

  中文提要：本模块只聚合证明。主声明 `ChemRelation.Result` 在 `Statements.lean`
  中证明；双方端点接口副本位于 `Proofs/LeftInterface.lean` 与
  `Proofs/RightInterface.lean`；桥前提与符号映射位于 `Definitions.lean`。
-/
import Statements
