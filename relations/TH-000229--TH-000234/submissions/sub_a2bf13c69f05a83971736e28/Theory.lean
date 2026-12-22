import Statements
import Definitions
import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic

/-!
# Relation between TH-000229 (`NO`) and TH-000234 (`RIMCONF`)

## English

This artifact proves a **conditional composition** (`conditionalComposition`,
`status = proved`) between:

* **Left (TH-000229, `NO`)**: natural orbitals and optimal rank-`k` Schmidt
  truncation in a finite-dimensional real principal expansion (`NO.diagOp`,
  `NO.truncOp`, `NO.tailWeightSq`, `NO.hsSq`, `NO.natOcc`, `NO.RankLe`, and the
  theorems `NO.trunc_error`, `NO.hsSq_eq_zero`, `NO.optimal_unnormalized`);
* **Right (TH-000234, `RIMCONF`)**: hard-confinement accessible-configuration
  restriction (`RIMCONF.ConfinementModel`, `RIMCONF.domainBarrier`,
  `RIMCONF.domainRate`, and `RIMCONF.barrier_finite_of_nonempty`,
  `RIMCONF.barrier_eq_top_of_empty`, `RIMCONF.no_path_from_agg_reaches_C`,
  `RIMCONF.barrier_agg_ge_sol`, `RIMCONF.rate_agg_le_sol`, `RIMCONF.rateConstant_top`).

In the shared candidate space (`Q = Fin n`), the discarded index domain is
`ChemRelation.tailDomain k = {i | k ≤ i.val}` and the funnel is the nonzero
coefficient (positive natural-occupation) support
`ChemRelation.coeffSupport c = {i | c i ≠ 0} = {i | 0 < NO.natOcc c i}`.
Under the explicit bridge premise `BP1` (`ChemRelation.bridgePremise`:
`M.Dagg = tailDomain k` and `M.C = coeffSupport c`), Left's `NO.OrderedWeights c`,
Right's model fields (`M.Dagg_subset_Dsol`, `M.energy_ge_reference`), and shared
`A > 0`, `kB > 0`, `T > 0`, the primary declaration `ChemRelation.Result` proves:

* empty overlap `M.Dagg ∩ M.C = ∅` iff `NO.tailWeightSq k c = 0`, iff exact
  recovery `NO.truncOp k c = NO.diagOp c`, iff zero Hilbert–Schmidt truncation
  error, iff infinite barrier `RIMCONF.domainBarrier M M.Dagg = ⊤`, and iff zero
  rate `RIMCONF.domainRate M A kB T M.Dagg = 0`; in this regime no continuous path
  in `M.Dagg` reaches `M.C` and `NO.RankLe (NO.diagOp c) k` holds;
* nonempty overlap `(M.Dagg ∩ M.C).Nonempty` iff strictly positive discarded
  weight and positive truncation error; moreover every rank-`k` approximation
  `X` has strictly positive error `NO.hsSq (NO.diagOp c - X) > 0` and `X ≠ NO.diagOp c`,
  while the barrier is finite and nonnegative with strictly positive rate, and
  Right's barrier/rate monotonicities `B(Dsol) ≤ B(Dagg)` and `k(Dagg) ≤ k(Dsol)` hold.

This is **not** `modelEquivalence` or `resultEquivalence`:
`ChemRelation.sameBarrierRate_differentTailWeight` proves that two domains can
have identical barriers (`B = 0`) and identical rates (`1`) while having different
discarded weights (`1` vs `9/25`), and `ChemRelation.bridgeFailure_decouples`
proves that removing `BP1` decouples Right's `(⊤, 0)` regime from Left's nonzero
discarded weight (`9/25`).  Non-empty concrete witnesses
`ChemRelation.Witness.witness_Result` (`k = 1`, lossy, `tailWeightSq = 9/25`,
`B = 2`, rate `exp(-2)`) and `ChemRelation.Witness.witness_Result_exact` (`k = 2`,
exact, `tailWeightSq = 0`, `B = ⊤`, rate `0`) instantiate the main theorem.

## 中文

本工件证明 `NO`（自然轨道与最优秩 $k$ 截断）与 `RIMCONF`（可达构型硬约束）之间的
**条件组合关系**（`conditionalComposition`，`status = proved`）。

在共享候选空间（$Q = \mathrm{Fin}\ n$）中，丢弃指标域为
`ChemRelation.tailDomain k = {i | k ≤ i.val}`，漏斗为非零系数（正自然占据数）
支撑 `ChemRelation.coeffSupport c = {i | c i ≠ 0} = {i | 0 < NO.natOcc c i}`。
在显式桥前提 `BP1`（`ChemRelation.bridgePremise`：`M.Dagg = tailDomain k` 且
`M.C = coeffSupport c`）、左端 `NO.OrderedWeights c`、右端模型结构自身字段
（`M.Dagg_subset_Dsol`、`M.energy_ge_reference`）以及共享参数
$A>0, k_B>0, T>0$ 下，主声明 `ChemRelation.Result` 证明：

* 漏斗交集为空 `M.Dagg ∩ M.C = ∅` 当且仅当丢弃尾权重 `NO.tailWeightSq k c = 0`，
  当且仅当精确恢复 `NO.truncOp k c = NO.diagOp c`、Hilbert–Schmidt 截断误差平方为零、
  势垒为无穷 `RIMCONF.domainBarrier M M.Dagg = ⊤`、速率为零
  `RIMCONF.domainRate M A kB T M.Dagg = 0`；此时完全位于 `M.Dagg` 内的连续路径不能到达
  `M.C`，且 `NO.RankLe (NO.diagOp c) k` 成立；
* 漏斗交集非空时，丢弃权重与截断误差严格为正，并且任意秩不超过 $k$ 的近似算子 `X`
  （由 `NO.optimal_unnormalized`）误差均严格为正且 `X ≠ NO.diagOp c`，而势垒有限
  （`≠ ⊤`）且非负、速率严格为正，同时右端单调性 `B(Dsol) ≤ B(Dagg)` 与
  `k(Dagg) ≤ k(Dsol)` 成立。

本关系**不是**模型等价或结果等价：`ChemRelation.sameBarrierRate_differentTailWeight`
证明相同势垒（$B=0$）与相同速率（$1$）可对应不同丢弃权重（$1$ 与 $9/25$）；
`ChemRelation.bridgeFailure_decouples` 证明去掉 `BP1` 后右端 $(\top, 0)$ 情形与左端
非零丢弃权重（$9/25$）解耦。具体非空见证 `ChemRelation.Witness.witness_Result`
（$k=1$ 有损情形：$9/25$、$B=2$、速率 $\mathrm{e}^{-2}$）与
`ChemRelation.Witness.witness_Result_exact`（$k=2$ 精确情形：$0$、$B=\top$、速率 $0$）
实例化了主定理。
-/

namespace ChemRelation

/-- Bilingual summary string for the checked relation. -/
def theory_summary : String :=
  "Conditional composition between NO rank-k Schmidt truncation and RIMCONF hard-confinement " ++
  "funnel barriers: under bridgePremise (M.Dagg = tailDomain k, M.C = coeffSupport c), " ++
  "M.Dagg ∩ M.C = ∅ iff tailWeightSq = 0 iff truncOp = diagOp iff B = ⊤ iff rate = 0; " ++
  "nonempty overlap gives positive optimal rank-k HS error for all rank-≤k X and finite B ≠ ⊤ with rate > 0. " ++
  "Quantities are not numerically equal/determined (sameBarrierRate_differentTailWeight) and BP1 is necessary " ++
  "(bridgeFailure_decouples). / 在显式域—漏斗桥 BP1 与双方继承假设下的条件组合：空交集对应零丢弃权重、" ++
  "精确恢复、无穷势垒与零速率；非空交集对应一切秩不超过 k 的近似误差严格为正与有限非负势垒、正速率。" ++
  "两侧数值量不互相决定（非结果等价），且桥前提不可去掉。"

end ChemRelation
