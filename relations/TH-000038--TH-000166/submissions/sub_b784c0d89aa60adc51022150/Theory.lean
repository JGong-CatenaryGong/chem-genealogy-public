/-
  ChemRelation — 关系工件 / relation artifact
  Entry module / 入口模块

  TH-000038 (Stern–Volmer Quenching, Stern–Volmer 猝灭理论)
    × TH-000166 (Beer–Lambert Absorption Law and Absorbance Additivity,
                 Beer–Lambert 吸收定律与吸光度加和性)

  关系类型：条件组合（`conditionalComposition`）。
  主声明：`ChemRelation.Result`。

  【中文】文件布局（关系纪律 v2 固定布局）：
  * `Proofs/LeftInterface.lean`  — 左端已接受工件的接口副本（TH-000038 v3,
    `sub_d2e369141c46dba5fd34e9ae`）；
  * `Proofs/RightInterface.lean` — 右端已接受工件的接口副本（TH-000166 v1,
    `sub_26611ac76dd4a25e93162266`）；
  * `Definitions.lean` — 桥前提与符号映射；
  * `Statements.lean` — 主声明 `ChemRelation.Result`、光学薄极限、严格放大、
    排除点与具体见证；
  * `Proofs.lean` — 聚合模块；本文件是入口。

  [English] Layout (the fixed relation-discipline layout):
  * `Proofs/LeftInterface.lean`  — interface copy of the accepted left artifact
    (TH-000038 v3, `sub_d2e369141c46dba5fd34e9ae`);
  * `Proofs/RightInterface.lean` — interface copy of the accepted right artifact
    (TH-000166 v1, `sub_26611ac76dd4a25e93162266`);
  * `Definitions.lean` — bridge premises and symbol mapping;
  * `Statements.lean` — the main declaration `ChemRelation.Result`, the optically
    thin limit, strict inflation, the exclusion point and concrete witnesses;
  * `Proofs.lean` — aggregator; this file is the entry point.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only minimal `Mathlib.*` modules are imported (no umbrella `Mathlib` import);
  every proof is complete and only the three standard axioms are used (see
  `axioms_policy` in `manifest.json` and the audit log `self_check.log`).
-/
import Proofs
