/-
  Theory TH-000078 — Fletcher–Reeves Conjugate-Gradient Geometry Optimization
  Definitions module.

  The card describes a gradient-based geometry-optimization algorithm acting on
  a differentiable molecular potential energy `U(q)`.  At iteration `k` one sets
  `g_k = ∇U(q_k)`, starts with `d_1 = -g_1`, and for `k ≥ 2`, provided
  `g_{k-1}ᵀ g_{k-1} ≠ 0`, uses the Fletcher–Reeves coefficient
  `β_k = (g_kᵀ g_k) / (g_{k-1}ᵀ g_{k-1})` and the search direction
  `d_k = -g_k + β_k d_{k-1}`.  The step is a one-dimensional minimizer
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)` and the geometry update is
  `q_{k+1} = q_k + α_k d_k`.

  The artifact keeps the recurrence in `n`-dimensional Euclidean space
  `Vec n = Fin n → ℝ` with the explicit dot product `dot`.  Positions and
  potential values are tagged with the kernel dimensions `Dimension.length` and
  `Dimension.energy`.  The gradient field is carried as data in
  `PotentialModel.grad`; identifying it with a Fréchet derivative of `U` is
  recorded as a premise gap in `report.json`.

  理论卡 TH-000078 —— Fletcher–Reeves 共轭梯度几何优化，定义模块。

  理论卡描述一个作用于可微分子势能 `U(q)` 的梯度型几何优化算法。第 `k` 步令
  `g_k = ∇U(q_k)`，初始方向 `d_1 = -g_1`；当 `k ≥ 2` 且
  `g_{k-1}ᵀ g_{k-1} ≠ 0` 时，取 Fletcher–Reeves 系数
  `β_k = (g_kᵀ g_k) / (g_{k-1}ᵀ g_{k-1})` 与搜索方向
  `d_k = -g_k + β_k d_{k-1}`。步长取一维极小化
  `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`，几何更新为
  `q_{k+1} = q_k + α_k d_k`。

  本工件在 `n` 维欧氏空间 `Vec n = Fin n → ℝ` 上以显式点积 `dot` 保留该递推。
  位置与势能值分别用 kernel 的 `Dimension.length` 与 `Dimension.energy` 量纲标注。
  梯度场作为 `PotentialModel.grad` 的数据携带；其与 `U` 的 Fréchet 导数的等同性
  作为前提缺口记录在 `report.json` 中。
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section

namespace FRCG

open ChemLean.Kernel

/-! ## Vectors, kernel tagging, and the algebraic recurrence
    向量、kernel 量纲标注与代数递推 -/

/-- Ambient configuration space `Vec n = Fin n → ℝ`.

构型空间 `Vec n = Fin n → ℝ`。 -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Tag a real configuration vector componentwise with the kernel SI length
dimension.

把实构型向量逐分量标注为 kernel 的 SI 长度量纲。 -/
def configuration {n : ℕ} (x : Vec n) : Fin n → Quantity Dimension.length :=
  fun i => ⟨x i⟩

/-- Tag a real potential value with the kernel SI energy dimension.

把实势能值标注为 kernel 的 SI 能量量纲。 -/
def potentialEnergy {n : ℕ} (U : Vec n → ℝ) (x : Vec n) : Quantity Dimension.energy :=
  ⟨U x⟩

/-- Tag a real gradient component with the dimension energy / length.

把实梯度分量标注为能量 / 长度量纲。 -/
def gradientComponent {n : ℕ} (g : Vec n) (i : Fin n) :
    Quantity (Dimension.energy - Dimension.length) :=
  ⟨g i⟩

/-- Euclidean dot product `xᵀ y = ∑ i, x i * y i`.

欧氏点积 `xᵀ y = ∑ i, x i * y i`。 -/
def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

/-- Squared Euclidean norm `‖x‖² = xᵀ x`.

平方欧氏范数 `‖x‖² = xᵀ x`。 -/
def normSq {n : ℕ} (x : Vec n) : ℝ := dot x x

/-- Initial Fletcher–Reeves direction `d₁ = -g₁`.

Fletcher–Reeves 初始方向 `d₁ = -g₁`。 -/
def initialDir {n : ℕ} (g : Vec n) : Vec n := -g

/-- Fletcher–Reeves coefficient `β_k = (g_kᵀ g_k) / (g_{k-1}ᵀ g_{k-1})`.

Fletcher–Reeves 系数 `β_k = (g_kᵀ g_k) / (g_{k-1}ᵀ g_{k-1})`。 -/
def frBeta {n : ℕ} (gprev g : Vec n) : ℝ := normSq g / normSq gprev

/-- Fletcher–Reeves direction `d_k = -g_k + β_k d_{k-1}`.

Fletcher–Reeves 方向 `d_k = -g_k + β_k d_{k-1}`。 -/
def frDir {n : ℕ} (gprev g dprev : Vec n) : Vec n :=
  -g + frBeta gprev g • dprev

/-- Geometry update `q_{k+1} = q_k + α_k d_k`.

几何更新 `q_{k+1} = q_k + α_k d_k`。 -/
def update {n : ℕ} (q : Vec n) (α : ℝ) (d : Vec n) : Vec n :=
  q + α • d

/-- One-dimensional energy profile `α ↦ U(q + α d)` along a search direction.

沿搜索方向的一维能量剖面 `α ↦ U(q + α d)`。 -/
def energyAlong {n : ℕ} (U : Vec n → ℝ) (q d : Vec n) : ℝ → ℝ :=
  fun α => U (update q α d)

/-! ## Model data

The potential and its gradient field are supplied as data.  The card assumes
`U` differentiable and writes `g_k = ∇U(q_k)`; the artifact represents the
gradient by `PotentialModel.grad` and does not reconstruct it from a Fréchet
derivative.

模型数据：势能及其梯度场作为数据给出。理论卡假设 `U` 可微并写作
`g_k = ∇U(q_k)`；本工件用 `PotentialModel.grad` 表示梯度，不从 Fréchet 导数
重新构造它。 -/

/-- A potential-energy model: a real potential `U` on `Vec n` together with its
gradient field `grad`, representing `q ↦ ∇U(q)`.

势能模型：`Vec n` 上的实势能 `U` 及其梯度场 `grad`，表示 `q ↦ ∇U(q)`。 -/
structure PotentialModel (n : ℕ) where
  /-- Molecular potential energy `U`. / 分子势能 `U`。 -/
  U : Vec n → ℝ
  /-- Gradient field `∇U`. / 梯度场 `∇U`。 -/
  grad : Vec n → Vec n

/-- A step choice `α` with `α ≥ 0` that minimizes `α ↦ U(q + α d)` over
`α ≥ 0`, i.e. the card's `α_k = argmin_{α ≥ 0} U(q_k + α d_k)`.

满足 `α ≥ 0` 且使 `α ↦ U(q + α d)` 在 `α ≥ 0` 上取极小的步长选择，即理论卡的
`α_k = argmin_{α ≥ 0} U(q_k + α d_k)`。 -/
structure StepChoice {n : ℕ} (U : Vec n → ℝ) (q d : Vec n) where
  /-- The chosen step `α`. / 所选步长 `α`。 -/
  step : ℝ
  /-- Non-negativity `α ≥ 0`. / 非负性 `α ≥ 0`。 -/
  nonneg : 0 ≤ step
  /-- Minimality over `α ≥ 0`: `U(q + α d) ≤ U(q + t d)` for all `t ≥ 0`. /
  在 `α ≥ 0` 上的极小性：对所有 `t ≥ 0` 有 `U(q + α d) ≤ U(q + t d)`。 -/
  minimal : ∀ t : ℝ, 0 ≤ t → U (update q step d) ≤ U (update q t d)

end FRCG
