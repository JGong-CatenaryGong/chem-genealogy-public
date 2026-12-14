/-
  TH-000203 — Second-Order Integrated Rate Law and Half-Life (SECONDORDER)

  Statements module: card-level results.

  Each theorem keeps the model assumptions visible through the explicit
  `SecondOrderLoss` parameter.  The primary theorem packages the reciprocal
  integrated law, closed form, initial half-life, local half-life, and the
  strict growth of successive half-lives.

  理论卡编号 TH-000203 —— 二阶积分速率方程与半衰期（SECONDORDER），陈述模块：
  卡片级结果。

  各定理通过显式参数 `SecondOrderLoss` 保留模型假设。主定理打包倒数积分
  方程、闭式解、初始半衰期、局部半衰期以及连续半衰期的严格增长。
-/

import Proofs

noncomputable section

namespace SECONDORDER

/-- Card-level reciprocal integrated rate law. -/
theorem reciprocal_integrated_law (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    1 / M.conc t - 1 / M.C0 = M.k * t :=
  reciprocal_law_aux M ht

/-- Card-level closed-form second-order trajectory. -/
theorem second_order_solution (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    M.conc t = M.solution t :=
  solution_eq_aux M ht

/-- The initial half-life has reciprocal product one with $kC_0$ and is
    attained at half the initial concentration. -/
theorem initial_half_life (M : SecondOrderLoss) :
    M.halfLife * (M.k * M.C0) = 1 ∧ M.conc M.halfLife = M.C0 / 2 :=
  ⟨halfLife_mul_aux M, solution_at_halfLife_aux M⟩

/-- From any nonnegative time, the interval `halfLifeFrom` halves the
    concentration at that time. -/
theorem local_half_life (M : SecondOrderLoss) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    M.conc (t0 + M.halfLifeFrom t0) = M.conc t0 / 2 :=
  local_half_life_aux M ht0

/-- The local half-life is affine in time with positive constant denominator. -/
theorem successive_half_life_formula (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    M.halfLifeFrom t = (1 + M.k * M.C0 * t) / (M.k * M.C0) :=
  halfLifeFrom_eq_aux M ht

/-- Successive half-lives are nondecreasing as time increases. -/
theorem successive_half_lives_nondecreasing (M : SecondOrderLoss) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) : M.halfLifeFrom t ≤ M.halfLifeFrom s :=
  halfLifeFrom_mono_aux M ht hts

/-- Successive half-lives strictly increase when the starting time strictly
    increases. -/
theorem successive_half_lives_strictly_increasing (M : SecondOrderLoss) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t < s) : M.halfLifeFrom t < M.halfLifeFrom s :=
  halfLifeFrom_strictMono_aux M ht hts

/-- In particular, every positive elapsed time makes the next half-life
    strictly longer than the initial half-life. -/
theorem half_life_after_positive_time (M : SecondOrderLoss) {t : ℝ} (ht : 0 < t) :
    M.halfLife < M.halfLifeFrom t :=
  halfLife_lt_halfLifeFrom_of_pos_aux M ht

/-- Primary card-level package for the single-reactant second-order loss. -/
theorem second_order_rate_law (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    (1 / M.conc t - 1 / M.C0 = M.k * t) ∧
    M.conc t = M.solution t ∧
    (M.halfLife * (M.k * M.C0) = 1 ∧ M.conc M.halfLife = M.C0 / 2) ∧
    M.conc (t + M.halfLifeFrom t) = M.conc t / 2 ∧
    M.halfLifeFrom t = (1 + M.k * M.C0 * t) / (M.k * M.C0) ∧
    (∀ s : ℝ, t ≤ s → M.halfLifeFrom t ≤ M.halfLifeFrom s) ∧
    (∀ s : ℝ, t < s → M.halfLifeFrom t < M.halfLifeFrom s) := by
  refine ⟨reciprocal_integrated_law M ht, second_order_solution M ht,
    initial_half_life M, local_half_life M ht, successive_half_life_formula M ht,
    (fun s hts => successive_half_lives_nondecreasing M ht hts),
    (fun s hts => successive_half_lives_strictly_increasing M ht hts)⟩

end SECONDORDER
