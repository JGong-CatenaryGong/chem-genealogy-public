/-
  Relation: the electrostatic (Feynman) force theorem (TH-000071, `EDEN`) and the
  potential-energy-surface stationary-point classification (TH-000075, `PESStat`).

  EDEN proves that at a configuration where the electronic (Feynman) gradient
  balances the nuclear repulsion, the derivative of the total energy along every
  nuclear displacement vanishes: `deriv total 0 = 0 ↔ electronicGradient =
  nuclearRepulsion` (`EDEN.force_and_balance`,
  `EDEN.balancedConfigurations_eq_stationary`).  That is a first-order statement
  and nothing more.  PESStat classifies a stationary geometry by the eigenvalues
  of the Hessian (`PESStat.stationaryPointClassification`), i.e. by second-order
  data.

  This file fixes the bridge objects: the potential-energy surface read along a
  straight line through the stationary geometry, the first-order balance
  predicate in those coordinates, and the energy along a single normal mode.

  关系：静电（Feynman）力定理（TH-000071，`EDEN`）与势能面驻点分类
  （TH-000075，`PESStat`）。

  EDEN 证明：在电子（Feynman）梯度与核间排斥相平衡的构型上，总能量沿任一
  核位移方向的导数都为零（`EDEN.force_and_balance`、
  `EDEN.balancedConfigurations_eq_stationary`）。这是一阶结论，仅此而已。
  PESStat 用 Hessian 本征值对驻点几何分类
  （`PESStat.stationaryPointClassification`），即用二阶数据。

  本文件固定桥接对象：沿穿过驻点几何的直线读取的势能面、该坐标下的一阶平衡
  谓词，以及沿单个简正模的能量。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators

namespace ChemRelation

open PESStat

/-- Energy of the model read along the straight line through the stationary
geometry in direction `v`: `t ↦ U(q₀ + t·v)`.

沿穿过驻点几何、方向为 `v` 的直线读取的模型能量：`t ↦ U(q₀ + t·v)`。 -/
def directionalEnergy {n : ℕ} (M : StationaryModel n) (v : Fin n → ℝ) : ℝ → ℝ :=
  fun t => M.potential (M.geometry + fun j => t * v j)

/-- The line energy is definitionally `U(q₀ + t·v)`.

    直线能量按定义为 `U(q₀ + t·v)`。 -/
@[simp] theorem directionalEnergy_apply {n : ℕ} (M : StationaryModel n) (v : Fin n → ℝ) (t : ℝ) :
    directionalEnergy M v t = M.potential (M.geometry + fun j => t * v j) := rfl

/-- First-order force balance in potential-energy-surface coordinates: the
energy slope vanishes in every direction at the stationary geometry.  This is
the shape of EDEN's conclusion `deriv total 0 = 0`.

势能面坐标下的一阶力平衡：在驻点几何处，沿每个方向的能量斜率都为零。这正是
EDEN 结论 `deriv total 0 = 0` 的形状。 -/
def ForceBalanced {n : ℕ} (M : StationaryModel n) : Prop :=
  ∀ v : Fin n → ℝ, deriv (directionalEnergy M v) 0 = 0

/-- Energy along the single normal mode `i`: `t ↦ U(q₀ + t·eᵢ)`.

沿单个简正模 `i` 的能量：`t ↦ U(q₀ + t·eᵢ)`。 -/
def modeEnergy {n : ℕ} (M : StationaryModel n) (i : Fin n) (t : ℝ) : ℝ :=
  M.potential (M.geometry + StationaryModel.modeDisplacement i t)

end ChemRelation
