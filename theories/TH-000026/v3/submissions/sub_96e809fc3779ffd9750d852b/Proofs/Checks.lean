import Proofs.Rate

/-!
# 非平凡性检查 / Non-triviality checks

【中文】本模块给出具体数值见证，说明主定理的结论不是定义展开或空洞陈述：
* 在 $A=2$、$\\lambda=3$、$k_B=1$、$T=2$、$x=\\lambda=3$ 处速率精确等于 $A=2$；
* 在 $x=0$ 处速率为 $2e^{-3/8}<2$，严格低于前因子；
* 关于 $x=\\lambda$ 对称的两个点 $x=2$ 与 $x=4$ 给出相同速率；
* 若违反 $\\lambda>0$（取 $\\lambda=-1$），势垒变负、速率超过前因子，说明 $\\lambda>0$ 不可省略。

[English] This module provides concrete numeric witnesses showing that the main theorem's
conclusions are neither definitional unfoldings nor vacuous:
* at $A=2$, $\\lambda=3$, $k_B=1$, $T=2$, $x=\\lambda=3$ the rate is exactly $A=2$;
* at $x=0$ the rate is $2e^{-3/8}<2$, strictly below the prefactor;
* the two points $x=2$ and $x=4$ symmetric about $x=\\lambda$ give the same rate;
* violating $\\lambda>0$ (taking $\\lambda=-1$) makes the barrier negative and the rate exceed the
  prefactor, so $\\lambda>0$ cannot be dropped.
-/

namespace EnergyGapLaw

/-- 【中文】$k(\\lambda)=A$ 的具体实例：`rateOf 2 3 1 2 3 = 2`。
[English] Concrete instance of $k(\\lambda)=A$: `rateOf 2 3 1 2 3 = 2`. -/
theorem rate_eval_lam : rateOf 2 3 1 2 3 = 2 := by
  norm_num [rateOf, barrier]

/-- 【中文】远离无活化点的具体取值：`rateOf 2 3 1 2 0 = 2 * exp(-(3/8))`。
[English] Concrete value away from the activation-free point:
`rateOf 2 3 1 2 0 = 2 * exp(-(3/8))`. -/
theorem rate_eval_zero : rateOf 2 3 1 2 0 = 2 * Real.exp (-(3 / 8)) := by
  norm_num [rateOf, barrier]

/-- 【中文】$x=0$ 处速率严格小于前因子：`rateOf 2 3 1 2 0 < rateOf 2 3 1 2 3`。
[English] The rate at $x=0$ is strictly below the prefactor:
`rateOf 2 3 1 2 0 < rateOf 2 3 1 2 3`. -/
theorem rate_eval_zero_lt_lam : rateOf 2 3 1 2 0 < rateOf 2 3 1 2 3 := by
  rw [rate_eval_zero, rate_eval_lam]
  have hexp : Real.exp (-(3 / 8)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  nlinarith

/-- 【中文】对称性的具体实例：`rateOf 2 3 1 2 2 = rateOf 2 3 1 2 4`（两点关于 $x=3$ 对称）。
[English] Concrete instance of symmetry: `rateOf 2 3 1 2 2 = rateOf 2 3 1 2 4` (the two points
are symmetric about $x=3$). -/
theorem rate_eval_symm : rateOf 2 3 1 2 2 = rateOf 2 3 1 2 4 := by
  norm_num [rateOf, barrier]

/-- 【中文】具体势垒值：`barrier 3 0 = 3/4`。
[English] Concrete barrier value: `barrier 3 0 = 3/4`. -/
theorem barrier_eval : barrier 3 0 = 3 / 4 := by
  norm_num [barrier]

/-- 【中文】若 $\\lambda<0$，势垒可以为负：`barrier (-1) 0 = -(1/4)`。
[English] If $\\lambda<0$ the barrier can be negative: `barrier (-1) 0 = -(1/4)`. -/
theorem barrier_negative_lam_demo : barrier (-1) 0 = -(1 / 4) := by
  norm_num [barrier]

/-- 【中文】若 $\\lambda<0$，速率可超过前因子：$2<k(0)$（$A=2$、$\\lambda=-1$、$k_B=1$、$T=2$）。
[English] If $\\lambda<0$ the rate can exceed the prefactor: $2<k(0)$ for $A=2$, $\\lambda=-1$,
$k_B=1$, $T=2$. -/
theorem rate_negative_lam_gt_prefactor : 2 < rateOf 2 (-1) 1 2 0 := by
  rw [show rateOf 2 (-1) 1 2 0 = 2 * Real.exp (1 / 8) by
    norm_num [rateOf, barrier]]
  have hexp : (1 : ℝ) < Real.exp (1 / 8) := by
    rw [Real.one_lt_exp_iff]
    norm_num
  nlinarith

/-- 【中文】单位参数模型上的无活化值：`rateOf 1 1 1 1 1 = 1`。
[English] Activation-free value on the unit-parameter model: `rateOf 1 1 1 1 1 = 1`. -/
theorem rate_eval_unit_lam : rateOf 1 1 1 1 1 = 1 := by
  norm_num [rateOf, barrier]

/-- 【中文】单位参数模型上偏离无活化点的速率仍为正：`0 < rateOf 1 1 1 1 0`。
[English] On the unit-parameter model the rate away from the activation-free point is still
positive: `0 < rateOf 1 1 1 1 0`. -/
theorem rate_eval_unit_zero_pos : 0 < rateOf 1 1 1 1 0 := by
  rw [show rateOf 1 1 1 1 0 = Real.exp (-(1 / 4)) by
    norm_num [rateOf, barrier]]
  exact Real.exp_pos _

end EnergyGapLaw
