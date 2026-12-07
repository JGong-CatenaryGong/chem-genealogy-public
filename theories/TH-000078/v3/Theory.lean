/-
  Theory TH-000078 — Fletcher–Reeves Conjugate-Gradient Geometry Optimization
  Root module.

  The artifact formalizes the card's Fletcher–Reeves recurrence for a molecular
  potential energy `U(q)` on `n`-dimensional Euclidean space:
  `g_k = ∇U(q_k)`, `d₁ = -g₁`,
  `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`,
  `d_k = -g_k + β_k d_{k-1}`,
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`, and
  `q_{k+1} = q_k + α_k d_k`.

  The primary theorem `FRCG.frcg_iteration_summary` proves that a single
  Fletcher–Reeves update never increases the potential, that `β_k ≥ 0`, and
  that — under the exact line-search orthogonality `g_kᵀ d_{k-1} = 0` — the new
  direction satisfies `g_kᵀ d_k = -‖g_k‖² ≤ 0`, strictly negative for a
  non-zero gradient.  The artifact thus captures the algebraic descent content
  of the recurrence.  It does not claim convergence for an arbitrary non-convex
  potential, nor does it formalize practical gradient or displacement
  termination thresholds; these remain outside the card's stated guarantees.

  Positions and potential values are tagged with the kernel dimensions
  `Dimension.length` and `Dimension.energy`.  There is no Fletcher–Reeves
  specific kernel interface, so the algorithm functions are local provisional
  definitions.  The gradient field is supplied as data and its identification
  with a Fréchet derivative is recorded as a premise gap.

  理论卡 TH-000078 —— Fletcher–Reeves 共轭梯度几何优化，根模块。

  本工件形式化理论卡中作用于 `n` 维欧氏空间上分子势能 `U(q)` 的
  Fletcher–Reeves 递推：
  `g_k = ∇U(q_k)`、`d₁ = -g₁`、
  `β_k = (g_kᵀ g_k)/(g_{k-1}ᵀ g_{k-1})`、
  `d_k = -g_k + β_k d_{k-1}`、
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`、以及
  `q_{k+1} = q_k + α_k d_k`。

  主定理 `FRCG.frcg_iteration_summary` 证明单步 Fletcher–Reeves 更新永不增大
  势能、`β_k ≥ 0`，并且在精确直线搜索正交性 `g_kᵀ d_{k-1} = 0` 下，新方向满足
  `g_kᵀ d_k = -‖g_k‖² ≤ 0`，非零梯度时严格为负。因此工件刻画了递推的代数下降
  内容；它不声称任意非凸势能均收敛，也不形式化实际梯度或位移终止阈值；这些保持
  在理论卡所声明的保证之外。

  位置与势能值分别用 kernel 的 `Dimension.length` 与 `Dimension.energy` 量纲标注。
  kernel 没有 Fletcher–Reeves 专用接口，因此算法函数为本地临时定义。梯度场作为
  数据给出，其与 Fréchet 导数的等同性记录为前提缺口。
-/
import Definitions
import Proofs
import Statements
