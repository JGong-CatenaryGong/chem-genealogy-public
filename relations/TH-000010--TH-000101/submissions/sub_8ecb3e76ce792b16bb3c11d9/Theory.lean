/-
# Entry module of the relation artifact / 关系工件入口模块

【中文】`LeftRelation`：TH-000010（RACI，锥形交叉受限可达机制）与 TH-000101（KKR，Kramers–Kronig 因果
光学响应）之间的形式化关系分析。入口导出双方接口副本（`Proofs/CommonInterface.lean`）、桥接定义
（`Proofs/CommonDefinitions.lean`）、主声明与见证（`Proofs/Statements.lean`）以及实例化证明
（`Proofs/RelationProofs.lean`）。主声明为 `LeftRelation.Result`。

[English] `LeftRelation`: formal relation analysis between TH-000010 (RACI, restricted access to conical
intersection mechanism) and TH-000101 (KKR, Kramers–Kronig causal optical response). The entry module
re-exports the verbatim interface copies (`Proofs/CommonInterface.lean`), the bridge definitions
(`Proofs/CommonDefinitions.lean`), the main declaration and witnesses (`Proofs/Statements.lean`) and the
instantiation proofs (`Proofs/RelationProofs.lean`). The primary declaration is `LeftRelation.Result`.
-/
import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface
import Proofs.CommonInterface
import Proofs.CommonDefinitions
import Proofs.Statements
import Proofs.RelationProofs
