/-
  TH-000134 — Flory–Stockmayer Gelation Criterion (FSGEL)
  Definitions module.

  The theory card describes the classical Flory–Stockmayer tree-like
  independent-bonding model of step-growth polymerisation.  An `f`-functional
  monomer (`f ≥ 3`) has `f - 1` independent potential outgoing bonds besides
  the incoming one; each potential bond forms independently with probability
  `p`, so the mean number of new bonds per visited unit is `(f - 1) p` and the
  critical conversion is `p_c = 1/(f-1)`.  If `q` is the probability that a
  branch reached through an existing bond eventually dies out, then `q` is the
  smallest root in `[0,1]` of the generating-function equation
  `q = (1 - p + p q)^(f-1)`.

  The mathematical core of the card lives on the number of outgoing bonds
  `n = f - 1`; the definitions below are therefore stated for a general
  `n : ℕ` (the number of outgoing bonds of a visited unit), together with
  `outgoingBonds : ℕ → ℕ` that turns a functionality `f` into `n = f - 1`.
  The card's generating function is `offspringGF n p s = (1 - p + p s)^n`,
  its least fixed point in `[0,1]` is `extinctionProb n p` (the card's `q`),
  and `survivalProb n p = 1 - extinctionProb n p` is the probability of the
  complementary event (an infinite tree-like cluster).

  理论卡 TH-000134 —— Flory–Stockmayer 凝胶化判据（FSGEL），定义模块。

  理论卡描述经典的 Flory–Stockmayer 树状独立成键逐步聚合模型。官能度为
  `f`（`f ≥ 3`）的单体在一条入键之外还有 `f - 1` 条独立潜在出键；每条
  潜在键以概率 `p` 独立形成，所以每个被访问单元新增键的平均数为
  `(f - 1) p`，临界转化率为 `p_c = 1/(f-1)`。令 `q` 为经已有键到达的支化
  分支最终灭绝的概率，则 `q` 是生成函数方程
  `q = (1 - p + p q)^(f-1)` 在 `[0,1]` 中的最小根。

  该理论的数学核心以出键数 `n = f - 1` 为参数；下面各定义对一般
  `n : ℕ`（被访问单元的出键数）陈述，并用 `outgoingBonds : ℕ → ℕ` 把官能度
  `f` 换成 `n = f - 1`。卡片的生成函数为
  `offspringGF n p s = (1 - p + p s)^n`，它在 `[0,1]` 中的最小不动点是
  `extinctionProb n p`（即卡片的 `q`），
  `survivalProb n p = 1 - extinctionProb n p` 是互补事件（无限树状簇）的概率。
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Monoid

noncomputable section

namespace FSGEL

/-- Number of outgoing bonds of an `f`-functional monomer: `n = f - 1`.

  官能度为 `f` 的单体的出键数：`n = f - 1`。 -/
def outgoingBonds (f : ℕ) : ℕ := f - 1

/-- Offspring generating function of the tree-like branching model:
`G(s) = (1 - p + p s)^n`, where `n` is the number of outgoing bonds of a
visited unit and `p` the independent bond-formation probability.

  树状支化模型的 offspring 生成函数：
`G(s) = (1 - p + p s)^n`，其中 `n` 是被访问单元的出键数，`p` 是每条键独立
形成的概率。 -/
def offspringGF (n : ℕ) (p s : ℝ) : ℝ := (1 - p + p * s) ^ n

/-- Mean number of new bonds per visited unit: `m = n p = (f - 1) p`.

  每个被访问单元新增键的平均数：`m = n p = (f - 1) p`。 -/
def meanOffspring (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

/-- Critical conversion `p_c = 1/n = 1/(f - 1)`: the reciprocal of the number
of outgoing bonds, at which the mean offspring number equals one.

  临界转化率 `p_c = 1/n = 1/(f - 1)`：出键数的倒数，此时平均后代数等于 1。 -/
def criticalConversion (n : ℕ) : ℝ := 1 / (n : ℝ)

/-- `q` is a fixed point of the offspring generating function in `[0,1]`.

  `q` 是 offspring 生成函数在 `[0,1]` 中的不动点。 -/
def FixedPoint (n : ℕ) (p q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ offspringGF n p q = q

/-- `q` is the smallest fixed point of the offspring generating function in
`[0,1]`; this is the card's selection rule for the extinction probability.

  `q` 是 offspring 生成函数在 `[0,1]` 中的最小不动点；这就是卡片对灭绝概率的
选取规则。 -/
def IsLeastFixedPoint (n : ℕ) (p q : ℝ) : Prop :=
  FixedPoint n p q ∧ ∀ r, FixedPoint n p r → q ≤ r

/-- The iterates `q_k = G^k(0)` of the offspring generating function starting
from `0`.

  从 `0` 出发的 offspring 生成函数迭代 `q_k = G^k(0)`。 -/
def extinctionIterate (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (offspringGF n p)^[k] 0

/-- Extinction probability `q = lim_k G^k(0)`, i.e. the least fixed point of
`G` in `[0,1]` (the card's `q`, selected as the smallest root).

  灭绝概率 `q = lim_k G^k(0)`，即 `G` 在 `[0,1]` 中的最小不动点（卡片中取
最小根的 `q`）。 -/
def extinctionProb (n : ℕ) (p : ℝ) : ℝ := ⨆ k : ℕ, extinctionIterate n p k

/-- Survival (gel) probability `1 - q`: the probability of an infinite
tree-like cluster.

  存活（凝胶）概率 `1 - q`：无限树状簇出现的概率。 -/
def survivalProb (n : ℕ) (p : ℝ) : ℝ := 1 - extinctionProb n p

end FSGEL
