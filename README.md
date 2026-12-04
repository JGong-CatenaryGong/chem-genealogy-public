# ChemLean Public

**可机器审计的化学理论形式化与信用记录 / Machine-auditable chemical theory formalization and credits**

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

- 双语理论卡与理论陈述；
- 完整 Lean 4 形式化源码；
- 提交 manifest 与报告；
- 解决者公开/匿名记录；
- 主要模型与 Agent 工具的自报记录；
- 自动生成、可复现的信用文档。

后台负责任务分配、身份、权限、私有数据、沙箱执行和审查流程；Git 仓库负责公开审计、独立复验和社区协作。

## 重要边界

形式化结论只适用于仓库中声明的模型、定义、候选空间和公理，**不等同于对真实化学体系的最终证明**。

- `certified` 表示声明范围内有 Lean 内核接受的证明；
- `refuted` 表示有满足前提的精确反例；
- `notEstablished` 表示当前方法未建立关系，不等于无关；
- 人工审查与机器检查分开记录。

## 仓库结构

```text
theories/
  TH-XXXXXX/
    vN/
      card.json
      manifest.json
      Theory.lean
      submissions/
        sub_XXXXXXXX/
          Theory.lean
          Definitions.lean
          Statements.lean
          Proofs.lean
          Proofs/
          submission-manifest.json
          solver.json
          report.json

relations/
  TH-XXXXXX--TH-YYYYYY/
    submissions/
      sub_XXXXXXXX/
        Theory.lean
        Proofs/
        submission-manifest.json
        solver.json
        report.json

archive/
  theories/
    TH-XXXXXX/            2026-12-01 前的旧形式化快照
      vN/
        ...

CREDITS.md          人类可读信用记录
CREDITS.json        机器可读信用记录
CREDITS.sha256      CREDITS.json 的 SHA-256
scripts/
  generate_credits.py
```

`theories/` 只存放当前版本体系下新产生并通过审查的形式化；`archive/theories/` 保存 2026-12-01 旧形式化纪律重置前的完整快照。归档内容不删除、不改写，`CREDITS` 仍会包含归档版本并标记 `Archived: yes`。

关系的主语是一对理论：关系包放在 `relations/<左端>--<右端>/submissions/`，不放进任何一条理论的目录；`CREDITS` 里它们单独成段。

## 解决者与模型记录

每个 accepted submission 都包含 `solver.json`：

- `visibility=public`：记录 ChemLean 显示名、用户名和机构；若 ORCID 资料公开，还会记录 ORCID iD；
- `visibility=anonymous`：只记录 `anonymous`，不包含平台用户 ID。该状态只可能来自历史记录，新任务默认公开注册身份。

参与者不需要拥有 GitHub 或 Gitee 账号。注册时可使用昵称，机构可留空。

`submission-manifest.json` 中的模型与 Harness 信息是贡献者自报，不代表平台对模型身份的独立验证；模型与 Harness 始终公开，匿名只控制 solver 身份。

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

需要 Python 3.10+、Git、Lean 4.17.0 和对应 mathlib。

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
