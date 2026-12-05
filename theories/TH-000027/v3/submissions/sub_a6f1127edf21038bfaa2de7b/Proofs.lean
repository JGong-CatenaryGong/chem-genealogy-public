/-
  Theory TH-000027 — FluorPhos
  Proofs.lean — 证明模块汇总 / Aggregator of the proof modules.

  【中文】本模块按依赖顺序汇总证明模块，供 `Statements.lean` 陈述层引用：
  * `Proofs.Branching`：S₁/T₁ 分支比的非负性、归一化（分支比之和为 1）与上界；
  * `Proofs.Ratio`：卡片三条核心陈述，包括主定理
    `LevelScheme.phosphorescenceYield_div_fluorescenceYield` 与显式变量版本；
  * `Proofs.Checks`：两个具体能级方案及数值产率/比值检查。
  [English] This module aggregates the proof modules in dependency order for the statement
  layer `Statements.lean`:
  * `Proofs.Branching`: nonnegativity, normalization (branching fractions sum to one), and
    upper bounds for the S₁/T₁ branching ratios;
  * `Proofs.Ratio`: the card's three core statements, including the main theorem
    `LevelScheme.phosphorescenceYield_div_fluorescenceYield` and its explicit-variable form;
  * `Proofs.Checks`: two concrete level schemes with numerical yield/ratio checks.
-/
import Proofs.Branching
import Proofs.Ratio
import Proofs.Checks
