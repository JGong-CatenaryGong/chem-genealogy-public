/-
  Theory TH-000078 — Fletcher–Reeves Conjugate-Gradient Geometry Optimization
  Concrete non-vacuity checks.

  These witnesses use one-dimensional real vectors and the quadratic potential
  `U(x) = (x - 1)²`.  They check that the hypotheses of the main results are
  satisfiable and that the conclusions are non-trivial in concrete numerical
  instances.

  理论卡 TH-000078 —— Fletcher–Reeves 共轭梯度几何优化，具体非空性检验。

  这些见证使用一维实向量与二次势能 `U(x) = (x - 1)²`，检验主定理的前提可满足，
  且结论在具体数值实例中非平凡。
-/
import Proofs.Core

noncomputable section

namespace FRCG

/-! ## One-dimensional witnesses / 一维见证 -/

/-- Constant one-dimensional vector with value `a`.

取常数值 `a` 的一维向量。 -/
def v1 (a : ℝ) : Vec 1 := fun _ => a

/-- The quadratic potential `U(x) = (x - 1)²` on `Vec 1`.

`Vec 1` 上的二次势能 `U(x) = (x - 1)²`。 -/
def parabola1 (x : Vec 1) : ℝ := (x 0 - 1) ^ 2

/-- The unit parabola has value `0` at the line-minimizing step `α = 1`.

单位抛物线在直线极小化步长 `α = 1` 处的值为 `0`。 -/
theorem witness_parabola_at_one :
    parabola1 (update (v1 0) (1 : ℝ) (v1 1)) = 0 := by
  simp [parabola1, update, v1]

/-- The unit parabola has value `1` at the origin.

单位抛物线在原点处的值为 `1`。 -/
theorem witness_parabola_at_zero : parabola1 (v1 0) = 1 := by
  simp [parabola1, v1]

/-- The step `α = 1` is indeed the minimizer of `α ↦ (α - 1)²` over `α ≥ 0`.

步长 `α = 1` 确实是 `α ↦ (α - 1)²` 在 `α ≥ 0` 上的极小点。 -/
def witnessStep : StepChoice parabola1 (v1 0) (v1 1) where
  step := 1
  nonneg := by norm_num
  minimal := by
    intro t _ht
    rw [witness_parabola_at_one]
    simp only [parabola1, update]
    positivity

/-- The concrete line-minimizing step strictly lowers the quadratic potential.

具体直线极小化步长严格降低二次势能。 -/
theorem witness_step_strict :
    parabola1 (update (v1 0) witnessStep.step (v1 1)) < parabola1 (v1 0) := by
  have hstep : witnessStep.step = 1 := rfl
  rw [hstep, witness_parabola_at_one, witness_parabola_at_zero]
  norm_num

/-- Concrete Fletcher–Reeves coefficient: for `g_{k-1} = 1` and `g_k = 2`, the
ratio `(g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})` equals `4`.

具体 Fletcher–Reeves 系数：对 `g_{k-1} = 1`、`g_k = 2`，比值
`(g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})` 等于 `4`。 -/
theorem witness_beta_ratio : frBeta (v1 1) (v1 2) = 4 := by
  simp [frBeta, normSq, dot, v1]
  norm_num

/-- Concrete initial descent: for `g₁ = 3` and `d₁ = -g₁`, one has
`g₁ᵀ d₁ = -9 < 0`.

具体初始下降：对 `g₁ = 3`、`d₁ = -g₁`，有 `g₁ᵀ d₁ = -9 < 0`。 -/
theorem witness_initial_descent : dot (v1 3) (initialDir (v1 3)) = -9 := by
  rw [dot_initialDir]
  simp [normSq, dot, v1]
  norm_num

/-- Concrete Fletcher–Reeves direction: with `g_{k-1} = g_k = 1` and
`d_{k-1} = 0`, the direction is `d_k = -1`, so `g_kᵀ d_k = -1 < 0`.

具体 Fletcher–Reeves 方向：当 `g_{k-1} = g_k = 1`、`d_{k-1} = 0` 时，
方向为 `d_k = -1`，故 `g_kᵀ d_k = -1 < 0`。 -/
theorem witness_direction_descent :
    dot (v1 1) (frDir (v1 1) (v1 1) (v1 0)) = -1 := by
  simp [frDir, frBeta, normSq, dot, v1]

/-- At a stationary gradient the Fletcher–Reeves direction vanishes in a
concrete instance.

在驻定梯度处，Fletcher–Reeves 方向在具体实例中消失。 -/
theorem witness_stationary_direction :
    frDir (v1 1) (v1 0) (v1 1) = 0 := by
  funext i
  simp [frDir, frBeta, normSq, dot, v1]

end FRCG
