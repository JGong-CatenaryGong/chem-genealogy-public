import Proofs.Limits

/-!
# 非平凡性检查 / Non-triviality checks

【中文】这些检查说明主定理并非定义展开、假设并非空洞：
* 数值实例（`K = 2`、`P = 3`）给出非常数的数值结果；
* `θ` 不是常值函数；
* 假设 `K > 0` 对结论 `θ < 1` 是必要的（`K = -2`、`P = 1` 时 `θ = 2`）。

[English] These checks show that the main results are not definitional unfoldings and that their
hypotheses are not vacuous:
* a numeric instance (`K = 2`, `P = 3`) evaluates to a nontrivial value;
* `θ` is not a constant function;
* the hypothesis `K > 0` is necessary for the conclusion `θ < 1` (`θ = 2` for `K = -2`, `P = 1`).
-/

namespace Langmuir

/-- 【中文】数值实例：`θ(3) = 6/7`（`K = 2`）。
[English] Numeric instance: `θ(3) = 6/7` for `K = 2`. -/
theorem theta_two_three : theta 2 3 = 6 / 7 := by
  norm_num [theta]

/-- 【中文】数值实例：线性化关系在 `K = 2`、`P = 3` 处给出 `P/θ = 7/2 = 1/2 + 3`。
[English] Numeric instance: the linearized relation gives `P/θ = 7/2 = 1/2 + 3` at `K = 2`, `P = 3`. -/
theorem linearization_two_three : 3 / theta 2 3 = 1 / 2 + 3 := by
  norm_num [theta]

/-- 【中文】`θ` 不是常值函数：`θ(0) = 0 < 2/3 = θ(1)`（`K = 2`）。
[English] `θ` is not constant: `θ(0) = 0 < 2/3 = θ(1)` for `K = 2`. -/
theorem theta_not_constant : theta 2 0 < theta 2 1 := by
  norm_num [theta]

/-- 【中文】数值实例：`k_a = 2`、`k_d = 4`（`K = 1/2`）、`P = 3` 时 `θ(3) = 3/5`，且平衡方程成立。
[English] Numeric instance: for `k_a = 2`, `k_d = 4` (`K = 1/2`) and `P = 3`, `θ(3) = 3/5` and the balance holds. -/
theorem balance_instance_two_four :
    theta (2 / 4) 3 = 3 / 5 ∧ 2 * 3 * (1 - theta (2 / 4) 3) = 4 * theta (2 / 4) 3 := by
  norm_num [theta]

/--
【中文】假设必要性：去掉 `K > 0` 后界 `θ < 1` 失败——`K = -2`、`P = 1` 时 `θ = 2`。

[English] Necessity of a hypothesis: without `K > 0` the bound `θ < 1` fails — `θ = 2` for
`K = -2` and `P = 1`.
-/
theorem hypothesis_K_pos_essential : theta (-2) 1 = 2 := by
  norm_num [theta]

end Langmuir
