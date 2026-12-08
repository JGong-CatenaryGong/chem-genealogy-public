/-
  TH-000134 — Flory–Stockmayer Gelation Criterion (FSGEL)
  Root module.

  The theory card identifies gelation with the loss of guaranteed extinction
  of a branching molecular lineage.  In the tree-like independent-bonding
  model, an `f`-functional monomer (`f ≥ 3`) has `f - 1` independent potential
  outgoing bonds besides the incoming one; each forms independently with
  probability `p`, so the mean number of new bonds per visited unit is
  `(f - 1) p` and the critical conversion is `p_c = 1/(f - 1)`.  The extinction
  probability `q` of a branch reached through an existing bond solves
  `q = (1 - p + p q)^(f-1)` and is selected as the smallest root in `[0,1]`.
  For `p ≤ p_c` one has `q = 1` (almost surely no infinite tree-like cluster);
  for `p > p_c` the smallest root satisfies `0 ≤ q < 1` (an infinite cluster
  has positive probability).

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model and notation: `outgoingBonds f = f - 1`,
    the offspring generating function `offspringGF n p s = (1 - p + p s)^n`,
    the mean offspring number `meanOffspring n p = n p`, the critical
    conversion `criticalConversion n = 1/n`, the fixed-point predicates
    `FixedPoint` / `IsLeastFixedPoint`, the iteration `extinctionIterate`,
    the extinction probability `extinctionProb` (the least fixed point, i.e.
    the card's `q`) and the survival probability `survivalProb = 1 - q`.
  * `Proofs.lean` proves the mathematics: the iterates from `0` are monotone
    and bounded by `1`, their supremum is a fixed point
    (`extinctionProb_fixed`) and is the least one
    (`extinctionProb_isLeastFixedPoint`); the strict Bernoulli inequality
    shows that every fixed point equals `1` when `n p ≤ 1`
    (`fixedPoint_eq_one_of_mean_le_one`); an explicit descending point gives
    `q < 1` and positive survival probability when `n p > 1`
    (`offspringGF_lt_self_of_supercritical`,
    `extinctionProb_lt_one_of_supercritical`); and the card's
    `p_c = 1/(f-1)` threshold is identified
    (`criticalConversion_outgoingBonds`, `criticalConversion_threshold`).
  * `Statements.lean` states the card-level capstone
    `flory_stockmayer_criterion`, the generating-function equation, the
    least-root rule, the critical conversion, the subcritical and
    supercritical regimes, and concrete three-functional instances
    (`p_c = 1/2`, and `q = 1/81`, `1 - q = 80/81` at `p = 9/10`).
  * `Theory.lean` (this file) imports the modules as the entry point.

  理论卡 TH-000134 —— Flory–Stockmayer 凝胶化判据（FSGEL），根模块。

  该理论把凝胶化与分子支化支系不再必然灭绝联系起来。在树状独立成键模型中，
官能度为 `f`（`f ≥ 3`）的单体在一条入键之外还有 `f - 1` 条独立潜在出键；
每条以概率 `p` 独立形成，所以每个被访问单元新增键的平均数为 `(f - 1) p`，
临界转化率为 `p_c = 1/(f - 1)`。经已有键到达的支化分支的灭绝概率 `q` 满足
`q = (1 - p + p q)^(f-1)`，并取 `[0,1]` 中的最小根。当 `p ≤ p_c` 时 `q = 1`
（几乎必然不存在无限树状簇）；当 `p > p_c` 时最小根满足 `0 ≤ q < 1`
（无限簇具有正出现概率）。

  工件组织如下。

  * `Definitions.lean` 固定模型与记号：`outgoingBonds f = f - 1`、offspring
    生成函数 `offspringGF n p s = (1 - p + p s)^n`、平均后代数
    `meanOffspring n p = n p`、临界转化率 `criticalConversion n = 1/n`、不动点
    谓词 `FixedPoint` / `IsLeastFixedPoint`、迭代 `extinctionIterate`、灭绝
    概率 `extinctionProb`（最小不动点，即卡片的 `q`）与存活概率
    `survivalProb = 1 - q`。
  * `Proofs.lean` 证明数学内容：从 `0` 出发的迭代单调且有上界 `1`，其上确界
    是不动点（`extinctionProb_fixed`）且为最小不动点
    （`extinctionProb_isLeastFixedPoint`）；严格 Bernoulli 不等式证明当
    `n p ≤ 1` 时每个不动点都等于 `1`（`fixedPoint_eq_one_of_mean_le_one`）；
    显式下降点给出 `n p > 1` 时 `q < 1` 与正存活概率
    （`offspringGF_lt_self_of_supercritical`、
    `extinctionProb_lt_one_of_supercritical`）；并识别卡片的 `p_c = 1/(f-1)`
    阈值（`criticalConversion_outgoingBonds`、`criticalConversion_threshold`）。
  * `Statements.lean` 陈述卡片级总定理 `flory_stockmayer_criterion`、生成函数
    方程、最小根规则、临界转化率、次临界与超临界两相，以及具体三官能度实例
    （`p_c = 1/2`；在 `p = 9/10` 时 `q = 1/81`、`1 - q = 80/81`）。
  * `Theory.lean`（本文件）作为入口 import 上述模块。
-/
import Statements
