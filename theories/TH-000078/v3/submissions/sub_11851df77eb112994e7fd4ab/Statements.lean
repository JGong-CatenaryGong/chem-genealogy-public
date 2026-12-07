/-
  Theory TH-000078 — Fletcher–Reeves Conjugate-Gradient Geometry Optimization
  Public statements.

  The primary theorem `FRCG.frcg_iteration_summary` collects the card's
  Fletcher–Reeves iteration at a single step `k ≥ 2`: for a potential model `M`,
  a current configuration `q = q_k`, a previous configuration `qprev = q_{k-1}`,
  a previous direction `dprev = d_{k-1}`, the coefficient
  `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`, the direction
  `d_k = -g_k + β_k d_{k-1}`, and a line-minimizing step
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`, it proves:
  * the step never increases the potential, `U(q_k + α_k d_k) ≤ U(q_k)`;
  * `β_k ≥ 0`;
  * `g_kᵀ d_k ≤ 0`, and `g_kᵀ d_k < 0` whenever `g_k ≠ 0`, under the exact
    line-search orthogonality `g_kᵀ d_{k-1} = 0`.

  Companion results record `d₁ = -g₁` as a descent direction, the exact value
  `β_k = 1` when consecutive gradients coincide, the equivalence
  `β_k = 0 ↔ g_k = 0`, the vanishing of `d_k` at a stationary gradient, and the
  fact that a strictly improving direction forces a strictly positive step and
  a genuine geometry change.

  理论卡 TH-000078 —— Fletcher–Reeves 共轭梯度几何优化，公开陈述。

  主定理 `FRCG.frcg_iteration_summary` 汇总理论卡在单步 `k ≥ 2` 的
  Fletcher–Reeves 迭代：对势能模型 `M`、当前构型 `q = q_k`、前一构型
  `qprev = q_{k-1}`、前一方向 `dprev = d_{k-1}`、系数
  `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`、方向
  `d_k = -g_k + β_k d_{k-1}` 以及直线极小化步长
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`，证明：
  * 该步永不增大势能，`U(q_k + α_k d_k) ≤ U(q_k)`；
  * `β_k ≥ 0`；
  * 在精确直线搜索正交性 `g_kᵀ d_{k-1} = 0` 下，`g_kᵀ d_k ≤ 0`，
    且当 `g_k ≠ 0` 时 `g_kᵀ d_k < 0`。

  配套结果记录 `d₁ = -g₁` 是下降方向、相邻梯度相同时 `β_k = 1`、
  `β_k = 0 ↔ g_k = 0`、驻定梯度处 `d_k` 消失，以及存在严格改进方向时步长
  严格为正且构型确实改变。
-/
import Proofs

noncomputable section

namespace FRCG

/-! ## Definitional readings of the card's formulas
    理论卡公式的定义性读法 -/

/-- Initial direction formula `d₁ = -g₁`.

初始方向公式 `d₁ = -g₁`。 -/
theorem frcg_initial_direction_formula {n : ℕ} (g : Vec n) : initialDir g = -g := rfl

/-- Coefficient formula `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`.

系数公式 `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`。 -/
theorem frcg_beta_formula {n : ℕ} (gprev g : Vec n) :
    frBeta gprev g = normSq g / normSq gprev := rfl

/-- Direction formula `d_k = -g_k + β_k d_{k-1}`.

方向公式 `d_k = -g_k + β_k d_{k-1}`。 -/
theorem frcg_direction_formula {n : ℕ} (gprev g dprev : Vec n) :
    frDir gprev g dprev = -g + frBeta gprev g • dprev := rfl

/-- Update formula `q_{k+1} = q_k + α_k d_k`.

更新公式 `q_{k+1} = q_k + α_k d_k`。 -/
theorem frcg_update_formula {n : ℕ} (q : Vec n) (α : ℝ) (d : Vec n) :
    update q α d = q + α • d := rfl

/-! ## Main results / 主要结果 -/

/-- Single-step Fletcher–Reeves summary at iteration `k ≥ 2`.

For a potential model `M`, current configuration `q = q_k`, previous
configuration `qprev = q_{k-1}`, previous direction `dprev = d_{k-1}`, a
positive previous squared gradient `‖g_{k-1}‖² > 0`, the exact line-search
orthogonality `g_kᵀ d_{k-1} = 0`, and a line-minimizing step `s` along
`d_k = -g_k + β_k d_{k-1}`:
* `U(q_k + α_k d_k) ≤ U(q_k)`;
* `β_k ≥ 0`;
* `g_kᵀ d_k ≤ 0`;
* `g_k ≠ 0 → g_kᵀ d_k < 0`.

第 `k ≥ 2` 步 Fletcher–Reeves 单步汇总。

对势能模型 `M`、当前构型 `q = q_k`、前一构型 `qprev = q_{k-1}`、前一方向
`dprev = d_{k-1}`、正的前一平方梯度 `‖g_{k-1}‖² > 0`、精确直线搜索正交性
`g_kᵀ d_{k-1} = 0`，以及沿 `d_k = -g_k + β_k d_{k-1}` 的直线极小化步长 `s`：
* `U(q_k + α_k d_k) ≤ U(q_k)`；
* `β_k ≥ 0`；
* `g_kᵀ d_k ≤ 0`；
* `g_k ≠ 0 → g_kᵀ d_k < 0`。 -/
theorem frcg_iteration_summary {n : ℕ} (M : PotentialModel n)
    (q qprev : Vec n) (dprev : Vec n)
    (hgprev : 0 < normSq (M.grad qprev))
    (horth : dot (M.grad q) dprev = 0)
    (s : StepChoice M.U q (frDir (M.grad qprev) (M.grad q) dprev)) :
    M.U (update q s.step (frDir (M.grad qprev) (M.grad q) dprev)) ≤ M.U q ∧
    0 ≤ frBeta (M.grad qprev) (M.grad q) ∧
    dot (M.grad q) (frDir (M.grad qprev) (M.grad q) dprev) ≤ 0 ∧
    (M.grad q ≠ 0 →
      dot (M.grad q) (frDir (M.grad qprev) (M.grad q) dprev) < 0) := by
  refine ⟨stepChoice_nonincrease s, frBeta_nonneg hgprev, ?_, ?_⟩
  · exact dot_frDir_nonpos horth
  · intro hg
    exact dot_frDir_neg horth hg

/-- Two consecutive Fletcher–Reeves updates do not increase the potential:
with `q₂ = q₁ + α₁ d₁`, one has `U(q₂ + α₂ d₂) ≤ U(q₁)` for any line-minimizing
steps `α₁` and `α₂`.

两次连续 Fletcher–Reeves 更新不增大势能：在 `q₂ = q₁ + α₁ d₁` 下，对任意直线
极小化步长 `α₁`、`α₂` 有 `U(q₂ + α₂ d₂) ≤ U(q₁)`。 -/
theorem frcg_two_step_nonincrease {n : ℕ} {U : Vec n → ℝ} {q1 d1 d2 : Vec n}
    (s1 : StepChoice U q1 d1)
    (s2 : StepChoice U (update q1 s1.step d1) d2) :
    U (update (update q1 s1.step d1) s2.step d2) ≤ U q1 :=
  le_trans (stepChoice_nonincrease s2) (stepChoice_nonincrease s1)

/-- A strictly improving search direction forces a strictly positive
line-minimizing step and a genuine change of configuration.

若搜索方向存在严格改进，则直线极小化步长严格为正，且构型确实改变。 -/
theorem frcg_step_positive_of_improves {n : ℕ} {U : Vec n → ℝ} {q d : Vec n}
    (s : StepChoice U q d)
    (h : ∃ t : ℝ, 0 < t ∧ U (update q t d) < U q) :
    0 < s.step ∧ update q s.step d ≠ q :=
  stepChoice_positive_of_improves s h

/-- The initial Fletcher–Reeves direction `d₁ = -g₁` is a descent direction:
`g₁ᵀ d₁ = -‖g₁‖² ≤ 0`, strictly negative for `g₁ ≠ 0`.

初始 Fletcher–Reeves 方向 `d₁ = -g₁` 是下降方向：
`g₁ᵀ d₁ = -‖g₁‖² ≤ 0`，且当 `g₁ ≠ 0` 时严格为负。 -/
theorem frcg_initial_direction_descent {n : ℕ} (g : Vec n) :
    dot g (initialDir g) = - normSq g ∧
    dot g (initialDir g) ≤ 0 ∧
    (g ≠ 0 → dot g (initialDir g) < 0) := by
  refine ⟨dot_initialDir g, ?_, ?_⟩
  · rw [dot_initialDir]
    exact neg_nonpos.mpr (normSq_nonneg g)
  · intro hg
    exact dot_initialDir_neg hg

/-- If consecutive gradients coincide with non-zero squared norm, the
Fletcher–Reeves coefficient equals `1`.

若相邻梯度相同且平方范数非零，Fletcher–Reeves 系数等于 `1`。 -/
theorem frcg_beta_self {n : ℕ} (M : PotentialModel n) (q : Vec n)
    (hg : normSq (M.grad q) ≠ 0) :
    frBeta (M.grad q) (M.grad q) = 1 :=
  frBeta_self hg

/-- The Fletcher–Reeves coefficient vanishes exactly at a stationary current
gradient, provided the previous squared gradient is non-zero.

在前一平方梯度非零时，Fletcher–Reeves 系数恰在当前梯度驻定时为零。 -/
theorem frcg_beta_eq_zero_iff {n : ℕ} (M : PotentialModel n) (q qprev : Vec n)
    (hgprev : normSq (M.grad qprev) ≠ 0) :
    frBeta (M.grad qprev) (M.grad q) = 0 ↔ M.grad q = 0 :=
  frBeta_eq_zero_iff hgprev

/-- At a stationary current gradient the Fletcher–Reeves direction vanishes,
which is the algebraic content of the gradient termination criterion mentioned
by the card.

在当前梯度驻定时 Fletcher–Reeves 方向消失，这是理论卡提到的梯度终止判据的
代数内容。 -/
theorem frcg_stationary_direction_vanishes {n : ℕ} (M : PotentialModel n)
    (q qprev : Vec n) (dprev : Vec n)
    (hgprev : normSq (M.grad qprev) ≠ 0) (hstat : M.grad q = 0) :
    frDir (M.grad qprev) (M.grad q) dprev = 0 :=
  frDir_eq_zero_of_grad_zero hstat hgprev

end FRCG
