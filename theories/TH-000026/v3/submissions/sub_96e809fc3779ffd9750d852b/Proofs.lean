import Proofs.Barrier
import Proofs.Rate
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块汇总各证明模块，供 `Statements.lean` 的陈述层引用：
* `Proofs.Barrier`：抛物线势垒的非负性、零点唯一性、正性判别、对称性与两侧严格单调性；
* `Proofs.Rate`：速率的正性、无活化点取值、上界与等号条件、对数恒等式、对称性、
  以及两侧的严格单调性；
* `Proofs.Checks`：具体数值见证与假设必要性检查。

[English] This module aggregates the proof modules for the statement layer `Statements.lean`:
* `Proofs.Barrier`: nonnegativity, unique zero, positivity criterion, symmetry and two-sided strict
  monotonicity of the parabolic barrier;
* `Proofs.Rate`: positivity, the activation-free value, the upper bound and its equality
  condition, the logarithmic identity, symmetry, and two-sided strict monotonicity of the rate;
* `Proofs.Checks`: concrete numeric witnesses and hypothesis-necessity checks.
-/
