import Proofs.Derivation
import Proofs.Properties
import Proofs.Limits
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块把各证明模块汇总在一起，供 `Statements.lean` 陈述层引用：
* `Proofs.Derivation`：由动态平衡解出 `θ`（推导、非空性、唯一性）；
* `Proofs.Properties`：界 `0 ≤ θ < 1` 与严格单调性；
* `Proofs.Limits`：低压极限、高压饱和极限、线性化关系；
* `Proofs.Checks`：非平凡性的数值检查。

[English] This module aggregates the proof modules for the statement layer `Statements.lean`:
* `Proofs.Derivation`: solving the balance for `θ` (derivation, non-vacuity, uniqueness);
* `Proofs.Properties`: the bounds `0 ≤ θ < 1` and strict monotonicity;
* `Proofs.Limits`: the low-pressure limit, the saturation limit and the linearized relation;
* `Proofs.Checks`: numeric non-triviality checks.
-/
