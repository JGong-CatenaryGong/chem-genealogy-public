/-
  ChemRelation — 关系工件 / relation artifact
  Entry module / 入口模块

  TH-000025 (Einstein A/B Coefficient Detailed-Balance Relation, Einstein 系数
             细平衡关系)
    × TH-000039 (Stokes Shift, Stokes 位移)

  【中文】关系类型：**数学巧合**（`mathematicalCoincidence`）。
  主声明：`ChemRelation.Result`。

  结论一句话：两侧的主定理是同一个"两点差分消去公共部分"代数模式的两个实例——
  左卡在对数坐标下用乘性标度作规范（细平衡只固定比值 `B₁₂/B₂₁ = g₂/g₁`），右卡在
  能量坐标下用加性零点作规范（Stokes 位移 `2λ` 与 `e₀₀` 无关）；两个规范群不同，
  因此两个实例不可互换，本工件既不声明化学蕴含、也不声明结果等价。

  文件布局（关系纪律 v2 固定布局）：
  * `Proofs/LeftInterface.lean`  — 左端已接受工件的逐字接口副本（TH-000025 v3,
    `sub_fdd11855e9da51582acc5542`）；
  * `Proofs/RightInterface.lean` — 右端已接受工件的逐字接口副本（TH-000039 v3,
    `sub_ac7fe162f522d9c79053609c`）；
  * `Definitions.lean` — 共享模式、符号映射与桥前提；
  * `Statements.lean` — 主声明 `ChemRelation.Result`（`Schema` / `Instances` /
    `Distinguishing` 三层）与具体见证；
  * `Proofs.lean` — 聚合模块；本文件是入口。

  [English] Relation kind: **mathematical coincidence**
  (`mathematicalCoincidence`).  Primary declaration: `ChemRelation.Result`.

  One-sentence conclusion: the two cards' main theorems are two instances of one
  and the same algebraic pattern "a two-point difference cancels the common part":
  the left card uses a multiplicative scale as gauge in log coordinates (detailed
  balance fixes only the ratio `B₁₂/B₂₁ = g₂/g₁`), the right card uses an additive
  zero as gauge in energy coordinates (the Stokes shift `2λ` is independent of
  `e₀₀`).  The two gauge groups differ, so the two instances cannot be
  interchanged; the artifact claims neither a chemical implication nor a result
  equivalence.

  Layout (the fixed relation-discipline layout):
  * `Proofs/LeftInterface.lean`  — verbatim interface copy of the accepted left
    artifact (TH-000025 v3, `sub_fdd11855e9da51582acc5542`);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the accepted right
    artifact (TH-000039 v3, `sub_ac7fe162f522d9c79053609c`);
  * `Definitions.lean` — the shared pattern, symbol mapping and bridge premises;
  * `Statements.lean` — the main declaration `ChemRelation.Result` (three layers
    `Schema` / `Instances` / `Distinguishing`) and concrete witnesses;
  * `Proofs.lean` — aggregator; this file is the entry point.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.  Only
  minimal `Mathlib.*` modules are imported (no umbrella `Mathlib` import); every
  proof is complete and only the three standard axioms are used (see the
  `axioms_policy` block in `manifest.json` and the local audit `Precheck.lean`).
-/
import Proofs
