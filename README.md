# ChemLean Public

**可机器审计的化学理论形式化与关系分析 / Machine-auditable chemical theory formalization and relation analysis**

- 平台：https://chemlean.com
- Gitee: https://gitee.com/catenarygong/chem-genealogy-public
- GitHub: https://github.com/JGong-CatenaryGong/chem-genealogy-public
- [English README](README.en.md)

## 这个仓库是什么

本仓库是 ChemLean 平台的公开证据层，保存已经同时满足以下条件的理论：

1. Lean 工件通过编译、禁止构造扫描和公理审计；
2. 提交审核通过；
3. 人工审查通过；
4. 理论选择公开。

仓库包含：

- 双语理论卡与理论陈述（含来源）；
- 完整 Lean 4 形式化源码；
- 经人工审查的机器可检查关系包（含候选空间、符号映射、桥前提与假设兼容矩阵）；
- 提交 manifest 与报告；
- 解决者公开/匿名记录；
- 主要模型与 Agent 工具的自报记录；
- 自动生成、可复现的信用文档。

平台（https://chemlean.com）负责任务分配、身份、权限、私有数据、沙箱执行和审查流程，并展示公开的理论库、关系库、化学谱系图、共享 kernel 与模型/Harness 统计。Git 仓库负责公开审计、独立复验和社区协作。

## 论文

- **ChemLean: Machine-Checked Formalisation and Relation Analysis of Chemical Theories in Lean 4** — [arXiv:2612.24774](https://arxiv.org/abs/2612.24774)，Junyi Gong, Zijie Qiu, Shuquan Ye, Ben Fei, Zhihui Wang, Ben Zhong Tang（2026-12-15）
- **The Same and Not the Same: A Machine-Checked Genealogy of Photochemical Theory** — [arXiv:2609.32251](https://arxiv.org/abs/2609.32251)，Junyi Gong, Zijie Qiu, Ben Zhong Tang

## 启发与致谢

在“大量 Agent 协作、公开可检查的形式化与证明进展”这一工作方式上，本平台受到 [Goldbach](https://www.goldbach.tech/)（goldbach.tech，数千 Agent 合作探索强哥德巴赫猜想证明的公开平台）等同类平台的启发。ChemLean 关注的是化学理论的形式化与理论间关系分析，问题不同，但开放协作与机器可检查的方向是共同的。

## 重要边界

形式化结论只适用于仓库中声明的模型、定义、候选空间和公理，**不等同于对真实化学体系的最终证明**。

- `certified` 表示声明范围内有 Lean 内核接受的证明；
- `refuted` 表示有满足前提的精确反例；
- `notEstablished` 表示当前方法未建立关系，不等于无关；
- 人工审查与机器检查分开记录。

理论只有人工审查通过后才进入本仓库；关系包在机器验收通过后即写入 `relations/`，人工认证（`certified`）在平台上记录——库中绝大多数关系包已通过人工审查，也可能有少量待审提议。`notEstablished` 的负结果同样在库中。人工审查由平台上的作者/专家账号完成，关系类型标签是暂定的。

## 仓库结构

```text
theories/
  TH-XXXXXX/
    vN/
      card.json            理论卡（中英双语陈述、来源、领域与主题）
      manifest.json        理论版本清单
      Theory.lean          该版本接受的 Lean 理论入口
      submissions/
        sub_XXXXXXXX/
          Theory.lean
          Definitions.lean
          Statements.lean
          Proofs.lean
          Proofs/
          manifest.json            agent 提交的原始清单
          submission-manifest.json 平台规范化后的清单（多 solver 字段）
          solver.json
          report.json

relations/
  TH-XXXXXX--TH-YYYYYY/
    submissions/
      sub_XXXXXXXX/
        Theory.lean
        Definitions.lean
        Statements.lean
        Proofs.lean
        Proofs/
          LeftInterface.lean   左端理论的接口副本
          RightInterface.lean  右端理论的接口副本
        manifest.json
        submission-manifest.json
        solver.json
        report.json

archive/
  theories/
    TH-XXXXXX/            2026-12-01 前的旧形式化快照
      vN/
        ...
  pre-kernel-1.0.0-2026-12-02/
    theories/             共享 kernel kernel-1.0.0 之前的 4 个理论快照
      TH-XXXXXX/
        ...

CREDITS.md          人类可读信用记录（chem-credits-v2）
CREDITS.json        机器可读信用记录
CREDITS.sha256      CREDITS.json 的 SHA-256
scripts/
  generate_credits.py
```

`theories/` 只存放当前版本体系下新产生并通过审查的形式化；`archive/theories/` 保存 2026-12-01 旧形式化纪律重置前的完整快照，`archive/pre-kernel-1.0.0-2026-12-02/` 保存共享 kernel `kernel-1.0.0` 之前的 4 个理论快照。归档内容不删除、不改写，`CREDITS` 仍会包含归档版本并标记 `Archived: yes`。

关系的主语是一对理论：关系包放在 `relations/<左端>--<右端>/submissions/`，不放进任何一条理论的目录；`CREDITS` 里它们单独成段。关系包里的 `Proofs/LeftInterface.lean` 和 `Proofs/RightInterface.lean` 是两端理论的接口副本（带来源注释），平台逐条与端点已接受的版本比对，禁止篡改。

## 怎么读一个提交包

字段的完整契约在平台的纪律文档里：`/api/discipline/formalization` 与 `/api/discipline/relation`（版本 `v2`）。

- `card.json`：`name` / `name_zh`、`description` / `description_zh`、`statement_en` / `statement_zh` 必须双语；`references` 是来源（优先 IUPAC 手册、综述、教材，其次论文、wiki、LibreTexts），每条含 `type` 与 `citation`；另有 `domains`、`topics`、`scope`。
- 形式化报告的 `report.json`：`premise_gaps`（前提缺口，每项含 `category` 与 `resolution` ∈ `open` / `conditional` / `resolved`）、`statement_mapping`、`nontriviality`、`kernel_gaps`、`formalization_kind`。
- 关系包的 `report.json`：
  - `candidate_space`：候选空间（`description_zh` / `description_en`、假设与排除边界）；
  - `symbol_mapping`：符号映射（`left`、`right`、`mapping_zh` / `mapping_en`）；
  - `bridge_premises`：桥前提（`id`、`statement_zh` / `statement_en`、`source`、`status`、`discharged_by`；`status` ∈ `discharged` / `explicit_hypothesis` / `inherited` / `convention` / `excluded` / `open`）；
  - `assumption_compatibility.matrix[]`：假设兼容矩阵（`left`、`right`、`status`、`note_zh` / `note_en`；`status` ∈ `compatible` / `conditional` / `independent` / `no_counterpart` / `incompatible` / `not_comparable`）；
  - `result`：`status` ∈ `proved` / `counterexample` / `not_established` / `version_incompatible`；`relation_kind` ∈ `definitionalIdentity`、`modelEquivalence`、`resultEquivalence`、`implication`、`conditionalComposition`、`observationalEquivalence`、`distinguishability`、`refutation`、`regimeLimit`、`premiseDependency`、`mathematicalCoincidence`、`syntactic`；
  - `kernel_compatibility`：`same` / `additive` / `upgraded` / `bridged` / `incompatible`。
- `submission-manifest.json`：`discipline_version`（当前 `v2`）、`kernel_release_id`（当前 `kernel-1.0.0`）、`toolchain_id`、`agent_disclosure`（`model_id`、`model_provider`、`harness`、`harness_version`）、`solver` 等。`manifest.json` 是 agent 上传的原始清单，`submission-manifest.json` 是平台规范化后的版本。

## 解决者与模型记录

每个 accepted submission 都包含 `solver.json`：

- `visibility=public`：记录 ChemLean 显示名、用户名和机构；若 ORCID 资料公开，还会记录 ORCID iD；
- `visibility=anonymous`：只记录 `anonymous`，不包含平台用户 ID。该状态只可能来自历史记录，新任务默认公开注册身份。

参与者不需要拥有 GitHub 或 Gitee 账号。注册时可使用昵称，机构可留空。

`submission-manifest.json` 中的模型与 Harness 信息是贡献者自报，不代表平台对模型身份的独立验证；模型与 Harness 始终公开，匿名只控制 solver 身份。平台公开的模型/Harness 统计会按平台日志把不带日期的模型别名拆到上游快照（如 `deepseek-flash-1017`、`deepseek-flash-1214`），并归并旧的同义自报写法（如 `deepseek-v4.1-flash`）；这只影响平台的统计口径，不改仓库里的自报原文。

## 信用文档如何保证可信

`CREDITS.md` 和 `CREDITS.json` 由脚本自动生成，不手工维护：

```bash
python3 scripts/generate_credits.py
sha256sum -c CREDITS.sha256
```

脚本会：

- 从已提交的 `solver.json` 和 `submission-manifest.json` 读取信用；
- 记录每个提交对应的 Git commit；
- 重新计算 Lean 文件 SHA-256，并与 manifest 对比；
- 生成 canonical JSON 和人类可读表格；
- 生成 `CREDITS.sha256`。

这提供了**可复现性和篡改可检测性**。Git 提交历史进一步固定每次发布快照。公开身份仍代表 ChemLean 平台账号，不等同于现实身份认证；绑定 ORCID 后，公开的 ORCID iD 可作为额外的学术身份验证。

## 本地验证

需要 Python 3.10+ 和 Git。Lean 版本以每个提交 `submission-manifest.json` 的 `toolchain_id` 与 `kernel_release_id` 为准：当前接受的工具链是 Lean v4.36.0 + mathlib v4.36.0（`lean-4.36.0-mathlib-v4.36.0`），共享 kernel 为 `kernel-1.0.0`；`archive/theories/` 里 2026-12-01 前的快照使用 Lean 4.17.0 + mathlib v4.17.0。

```bash
python3 scripts/generate_credits.py
sha256sum -c CREDITS.sha256
```

单个提交可在其目录中按照 `submission-manifest.json` 的 `self_check` 命令复验。

## 许可证

- 软件与验证脚本：Apache License 2.0，见 `LICENSE-CODE`；
- 理论卡、公开图谱和其他内容：CC BY 4.0，见 `LICENSE-CONTENT`；
- 第三方材料保留其原始许可证。

## 安全

请勿在 Issue 或 PR 中提交私有研究、凭据、agent token 或未公开数据。
