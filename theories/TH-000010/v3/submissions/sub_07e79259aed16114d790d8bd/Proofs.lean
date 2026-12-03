import Proofs.Derivation
import Proofs.Properties
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块把各证明模块汇总在一起，供 `Statements.lean` 陈述层引用：
* `Proofs.Derivation`：非辐射速率的正性与关于可达势垒的严格递减性（含双向判据）；
* `Proofs.Properties`：量子产额的正性、上界 $1$、关于 $k_{nr}$ 的严格递减性（含双向判据）与双通道分解恒等式；
* `Proofs.Checks`：非平凡性检查、具体数值检查与三条正性假设的必要性检查。

[English] This module aggregates the proof modules for the statement layer `Statements.lean`:
* `Proofs.Derivation`: positivity of the nonradiative rate and its strict decrease in the access barrier
  (with the bidirectional criterion);
* `Proofs.Properties`: positivity of the quantum yield, the bound $1$, its strict decrease in $k_{nr}$ (with
  the bidirectional criterion) and the two-channel decomposition identity;
* `Proofs.Checks`: non-triviality checks, concrete numerical checks and necessity checks for the three
  positivity hypotheses.
-/
