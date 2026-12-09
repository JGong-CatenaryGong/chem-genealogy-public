/-
  Relation TH-000053 ⟷ TH-000058 — definitions module / 定义模块（再导出）.

  【中文】桥接前提 `ChemRelation.LCABridge`（别名 `ChemRelation.bridgePremise`）与主声明
  `ChemRelation.Result` 均在 `Statements.lean` 中声明；本模块按纪律的固定布局保留，
  只把 `Statements` 再导出，使任何模块都能看到桥前提与主声明。

  [English] The bridge premise `ChemRelation.LCABridge` (alias `ChemRelation.bridgePremise`) and the
  primary declaration `ChemRelation.Result` are declared in `Statements.lean`; this module keeps the
  discipline's fixed layout and re-exports `Statements`, so every module sees the bridge premise and the
  primary declaration.
-/
import Statements
