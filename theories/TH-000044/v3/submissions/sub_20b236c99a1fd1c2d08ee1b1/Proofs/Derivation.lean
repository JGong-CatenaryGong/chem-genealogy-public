import Definitions

/-!
# 推导：由动态平衡解出覆盖度 / Derivation: solving the kinetic balance for the coverage

【中文】本模块给出卡片第一句的推导：在 `K = k_a / k_d > 0`、`P ≥ 0` 下，吸附与脱附速率相等
`k_a · P · (1 - θ) = k_d · θ` 唯一确定 `θ = θ(P) = K·P / (1 + K·P)`。
这里只使用卡片明确写出的假设：Lean 的实数除法约定下 `0 < k_a / k_d` 已经蕴含 `k_d ≠ 0`，
无需单独假设两个速率常数为正。

[English] This module derives the first sentence of the card: for `K = k_a / k_d > 0` and `P ≥ 0`,
the balance `k_a · P · (1 - θ) = k_d · θ` between the adsorption and desorption rates determines
`θ = θ(P) = K·P / (1 + K·P)` uniquely. Only hypotheses written on the card are used: under Lean's
convention for real division, `0 < k_a / k_d` already forces `k_d ≠ 0`, so no separate positivity of
the two rate constants is assumed.
-/

namespace Langmuir

/-- 【中文】由 `K = k_a / k_d > 0` 推出 `k_d ≠ 0`（Lean 中 `k_a / 0 = 0`）。
[English] `K = k_a / k_d > 0` forces `k_d ≠ 0` (in Lean `k_a / 0 = 0`). -/
theorem kd_ne_zero_of_K_pos {ka kd K : ℝ} (hK : 0 < K) (hKdef : K = ka / kd) : kd ≠ 0 := by
  intro h
  rw [h, div_zero] at hKdef
  exact lt_irrefl 0 (hKdef ▸ hK)

/-- 【中文】`K = k_a / k_d > 0` 等价地改写为 `k_a = K · k_d`。
[English] `K = k_a / k_d > 0` can be rewritten as `k_a = K · k_d`. -/
theorem ka_eq_mul_K_of_K_pos {ka kd K : ℝ} (hK : 0 < K) (hKdef : K = ka / kd) : ka = K * kd := by
  have h := div_mul_cancel₀ ka (kd_ne_zero_of_K_pos hK hKdef)
  rw [← hKdef] at h
  exact h.symm

/-- 【中文】在 `K > 0`、`P ≥ 0` 下 `θ` 的分母严格为正：`0 < 1 + K·P`。
[English] The denominator of θ is strictly positive for `K > 0` and `P ≥ 0`: `0 < 1 + K·P`. -/
theorem one_add_mul_pos_of_nonneg {K P : ℝ} (hK : 0 < K) (hP : 0 ≤ P) : 0 < 1 + K * P := by
  have hKP : 0 ≤ K * P := mul_nonneg hK.le hP
  linarith

/--
【中文】卡片推导：在等价独立位点、无横向相互作用的单分子层吸附模型中，吸附速率与脱附速率相等
（`k_a · P · (1 - θ) = k_d · θ`）。给定卡片假设 `0 < K`、`K = k_a / k_d`、`0 ≤ P`，平衡方程的
任何解都等于 `θ(P) = K·P / (1 + K·P)`。

[English] The card derivation: in the monolayer model on equivalent independent sites without lateral
interactions, the adsorption rate equals the desorption rate
(`k_a · P · (1 - θ) = k_d · θ`). Under the card hypotheses `0 < K`, `K = k_a / k_d`, `0 ≤ P`, every
solution of the balance equals `θ(P) = K·P / (1 + K·P)`.
-/
theorem theta_eq_of_balance {ka kd K P θ : ℝ} (hK : 0 < K) (hKdef : K = ka / kd) (hP : 0 ≤ P)
    (hbal : ka * P * (1 - θ) = kd * θ) : θ = theta K P := by
  have hkd := kd_ne_zero_of_K_pos hK hKdef
  have hka := ka_eq_mul_K_of_K_pos hK hKdef
  have hden := one_add_mul_pos_of_nonneg hK hP
  rw [hka] at hbal
  -- 两边约去 `k_d`：`K·P·(1 - θ) = θ`。 Cancel `k_d` on both sides.
  have h1 : K * P * (1 - θ) = θ :=
    mul_left_cancel₀ hkd (by nlinarith [hbal])
  unfold theta
  rw [eq_div_iff hden.ne']
  -- `θ·(1 + K·P) = K·P`
  nlinarith [h1]

/--
【中文】非空性：`θ(P)` 本身满足平衡方程，因此 `theta_eq_of_balance` 的假设在每个 `P ≥ 0` 处
都可满足（定理并非空洞成立）。

[English] Non-vacuity: `θ(P)` itself satisfies the balance, so the hypotheses of
`theta_eq_of_balance` are satisfiable at every `P ≥ 0` (the theorem does not hold vacuously).
-/
theorem theta_satisfies_balance {ka kd K P : ℝ} (hK : 0 < K) (hKdef : K = ka / kd) (hP : 0 ≤ P) :
    ka * P * (1 - theta K P) = kd * theta K P := by
  have hka := ka_eq_mul_K_of_K_pos hK hKdef
  have hden := one_add_mul_pos_of_nonneg hK hP
  rw [hka]
  unfold theta
  field_simp [ne_of_gt hden]
  ring

/--
【中文】唯一性：在同一压力 `P ≥ 0` 下，平衡方程的任意两个解相等。因此动态平衡把覆盖度
唯一确定为压力的函数 `θ(P)`。

[English] Uniqueness: at the same pressure `P ≥ 0`, any two solutions of the balance coincide.
Hence the kinetic balance determines the coverage uniquely as a function `θ(P)` of the pressure.
-/
theorem balance_unique {ka kd K P θ₁ θ₂ : ℝ} (hK : 0 < K) (hKdef : K = ka / kd) (hP : 0 ≤ P)
    (h₁ : ka * P * (1 - θ₁) = kd * θ₁) (h₂ : ka * P * (1 - θ₂) = kd * θ₂) : θ₁ = θ₂ :=
  (theta_eq_of_balance hK hKdef hP h₁).trans (theta_eq_of_balance hK hKdef hP h₂).symm

end Langmuir
