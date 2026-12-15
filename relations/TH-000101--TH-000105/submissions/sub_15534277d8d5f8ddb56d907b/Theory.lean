/-
  Entry module for the relation between TH-000101 (Kramers–Kronig causal
  optical-response relations) and TH-000105 (Fano discrete–continuum
  interference lineshape).

  The formal result is the separating (negative) relation proved in
  `Statements.lean` as `ChemRelation.Result`: the real, continuum-normalized
  Fano profile cannot be aligned with a Kramers–Kronig susceptibility component
  or with the whole real-frequency susceptibility while retaining the
  Kramers–Kronig causal analytic datum, bare Kramers–Kronig relations, or odd
  absorption.  Bridge lemmas are in `Proofs.lean`; the interface copies of the
  two accepted artifacts are in `Proofs/LeftInterface.lean` and
  `Proofs/RightInterface.lean`.

  TH-000101 与 TH-000105 关系的入口模块。形式结果是由 `Statements.lean` 中的
  `ChemRelation.Result` 证明的分离（否定）关系：实值、连续谱归一的 Fano 线型不能
  与 Kramers–Kronig 极化率分量（或实频整体极化率）对齐，同时保留
  Kramers–Kronig 因果解析数据、裸 Kramers–Kronig 关系或奇吸收。桥接引理见
  `Proofs.lean`；两个已接受工件的接口副本位于 `Proofs/LeftInterface.lean` 与
  `Proofs/RightInterface.lean`。
-/
import Proofs
import Statements
