/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Proofs/Core.lean — 核心指数/对数引理与基本性质
  Core exponential/logarithm lemmas and basic properties

  【中文】本模块证明：
  1. 一般指数比较引理 `exp_neg_div_lt_iff`：对正参数，
     $A e^{-B/\theta}<C e^{-D/\theta}$ 当且仅当 $D-B<\theta\ln(C/A)$；
  2. 阈值对数恒等式 `log_threshold_eq`：把
     $\ln\big((\mathrm{HSO}^2A_S)/A_I\big)$ 化为卡片形式
     $2\ln(\mathrm{HSO})+\ln(A_S/A_I)$；
  3. 势垒非负与速率常数正性等基本性质。

  [English] This module proves:
  1. the general exponential comparison lemma `exp_neg_div_lt_iff`: for positive
     parameters, $A e^{-B/\theta}<C e^{-D/\theta}$ holds if and only if
     $D-B<\theta\ln(C/A)$;
  2. the threshold logarithm identity `log_threshold_eq`, rewriting
     $\ln\big((\mathrm{HSO}^2A_S)/A_I\big)$ to the card's form
     $2\ln(\mathrm{HSO})+\ln(A_S/A_I)$;
  3. basic properties: nonnegativity of the barriers and positivity of the rate
     constants.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ICvsISC
namespace TwoChannelModel

/-- 【中文】一般指数比较引理。设 $A,C,\theta>0$，则
$$A\exp\!\Big(-\frac{B}{\theta}\Big)<C\exp\!\Big(-\frac{D}{\theta}\Big)
\iff D-B<\theta\ln\frac{C}{A}.$$
证明：两边取对数并利用 $\ln$ 的严格单调性，再乘以正数 $\theta$。

[English] General exponential comparison lemma. For $A,C,\theta>0$,
$$A\exp\!\Big(-\frac{B}{\theta}\Big)<C\exp\!\Big(-\frac{D}{\theta}\Big)
\iff D-B<\theta\ln\frac{C}{A}.$$
Proof: take logarithms of both sides (strict monotonicity of $\ln$) and multiply by the
positive number $\theta$. -/
theorem exp_neg_div_lt_iff {A C B D θ : ℝ} (hA : 0 < A) (hC : 0 < C) (hθ : 0 < θ) :
    A * Real.exp (-(B / θ)) < C * Real.exp (-(D / θ)) ↔
      D - B < θ * Real.log (C / A) := by
  have hEB : 0 < Real.exp (-(B / θ)) := Real.exp_pos _
  have hED : 0 < Real.exp (-(D / θ)) := Real.exp_pos _
  rw [← Real.log_lt_log_iff (mul_pos hA hEB) (mul_pos hC hED),
    Real.log_mul (ne_of_gt hA) (ne_of_gt hEB),
    Real.log_mul (ne_of_gt hC) (ne_of_gt hED),
    Real.log_exp, Real.log_exp,
    Real.log_div (ne_of_gt hC) (ne_of_gt hA)]
  constructor
  · intro h
    have h3 : -(B / θ) - -(D / θ) < Real.log C - Real.log A := by linarith
    have h4 : (D - B) / θ = -(B / θ) - -(D / θ) := by ring
    rw [← h4] at h3
    have h5 := (div_lt_iff₀ hθ).mp h3
    linarith
  · intro h
    have h6 : (D - B) / θ < Real.log C - Real.log A := by
      rw [div_lt_iff₀ hθ]
      linarith
    have h4 : (D - B) / θ = -(B / θ) - -(D / θ) := by ring
    rw [h4] at h6
    linarith

/-- 【中文】阈值对数恒等式：
$$\ln\frac{\mathrm{HSO}^2A_S}{A_I}=2\ln(\mathrm{HSO})+\ln\frac{A_S}{A_I}.$$

[English] Threshold logarithm identity:
$$\ln\frac{\mathrm{HSO}^2A_S}{A_I}=2\ln(\mathrm{HSO})+\ln\frac{A_S}{A_I}.$$ -/
theorem log_threshold_eq (M : TwoChannelModel) :
    Real.log ((M.HSO ^ 2 * M.A_S) / M.A_I) =
      2 * Real.log M.HSO + Real.log (M.A_S / M.A_I) := by
  have hHSO2 : M.HSO ^ 2 ≠ 0 := ne_of_gt (pow_pos M.HSO_pos 2)
  have hAS : M.A_S ≠ 0 := ne_of_gt M.A_S_pos
  have hAI : M.A_I ≠ 0 := ne_of_gt M.A_I_pos
  rw [Real.log_div (mul_ne_zero hHSO2 hAS) hAI,
    Real.log_mul hHSO2 hAS, Real.log_pow, Real.log_div hAS hAI]
  ring

/-- 【中文】内转换势垒非负：$B_I(x)\ge 0$（平方除以正数）。

[English] The internal-conversion barrier is nonnegative: $B_I(x)\ge 0$ (a square
divided by a positive number). -/
theorem barrierIC_nonneg (M : TwoChannelModel) (x : ℝ) : 0 ≤ M.barrierIC x := by
  unfold barrierIC
  exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) M.lambda_I_pos))

/-- 【中文】系间窜越势垒非负：$B_S(x)\ge 0$。

[English] The intersystem-crossing barrier is nonnegative: $B_S(x)\ge 0$. -/
theorem barrierISC_nonneg (M : TwoChannelModel) (x : ℝ) : 0 ≤ M.barrierISC x := by
  unfold barrierISC
  exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) M.lambda_S_pos))

/-- 【中文】内转换速率常数为正：$k_{IC}>0$。

[English] The internal-conversion rate constant is positive: $k_{IC}>0$. -/
theorem kIC_pos (M : TwoChannelModel) (x : ℝ) : 0 < M.kIC x := by
  rw [kIC_eq]
  exact mul_pos M.A_I_pos (Real.exp_pos _)

/-- 【中文】系间窜越速率常数为正：$k_{ISC}>0$。

[English] The intersystem-crossing rate constant is positive: $k_{ISC}>0$. -/
theorem kISC_pos (M : TwoChannelModel) (x : ℝ) : 0 < M.kISC x := by
  rw [kISC_eq]
  exact mul_pos (mul_pos (pow_pos M.HSO_pos 2) M.A_S_pos) (Real.exp_pos _)

end TwoChannelModel
end ICvsISC
