/-
  Statements of the EDEN ⟷ PESStat relation.

  EDEN ⟷ PESStat 关系的命题陈述。
-/
import Definitions

noncomputable section
open scoped BigOperators

namespace ChemRelation

open PESStat

/-- ① EDEN 的一阶结论在势能面坐标下的对应：驻点几何处沿任意方向的能量斜率
    为零（`deriv total 0 = 0`）。
    ① EDEN's first-order conclusion in potential-energy-surface coordinates:
    the energy slope vanishes in every direction at the stationary geometry. -/
def balanceStatement (n : ℕ) (M : StationaryModel n) : Prop :=
  ForceBalanced M

/-- ② 沿单个简正模的能量是精确的二次式：`U(q₀ + t·eᵢ) − U(q₀) = ½ λᵢ t²`。
    ② The energy along a single normal mode is exactly quadratic:
    `U(q₀ + t·eᵢ) − U(q₀) = ½ λᵢ t²`. -/
def modeEnergyStatement {n : ℕ} (M : StationaryModel n) : Prop :=
  ∀ (i : Fin n) (t : ℝ), modeEnergy M i t - M.level = (1 / 2) * M.curvature i * t ^ 2

/-- ③ 负曲率模态给出显式下降方向：`λᵢ < 0` 且 `t ≠ 0` 时能量严格低于驻点值。
    ③ A negative-curvature mode gives an explicit descent direction: for
    `λᵢ < 0` and `t ≠ 0` the energy is strictly below the stationary value. -/
def descentStatement {n : ℕ} (M : StationaryModel n) : Prop :=
  ∀ (i : Fin n), M.curvature i < 0 → ∀ t : ℝ, t ≠ 0 → modeEnergy M i t < M.level

/-- ④ 一阶平衡不足以判定稳定性：力平衡成立且存在负本征值时，驻点几何不是
    局部极小点。
    ④ First-order balance is insufficient: when balance holds and a negative
    eigenvalue exists, the stationary geometry is not a local minimum. -/
def insufficiencyStatement {n : ℕ} (M : StationaryModel n) : Prop :=
  ForceBalanced M → (∃ i : Fin n, M.curvature i < 0) → ¬ M.IsLocalMinimum

/-- ⑤ 二阶数据足以判定稳定性：正定 Hessian 给出局部极小点。
    ⑤ Second-order data suffices: a positive definite Hessian gives a local
    minimum. -/
def classificationStatement {n : ℕ} (M : StationaryModel n) : Prop :=
  M.IsPositiveDefinite → M.IsLocalMinimum

/-- 关系的主命题：一阶平衡、模态能量的精确二次式、下降方向、一阶不平衡的
    不足与二阶分类同时成立。

    The main proposition: first-order balance, the exact quadratic mode energy,
    descent directions, the insufficiency of first order and the second-order
    classification hold together. -/
def Result (n : ℕ) (M : StationaryModel n) : Prop :=
  balanceStatement n M ∧ modeEnergyStatement M ∧ descentStatement M ∧
    insufficiencyStatement M ∧ classificationStatement M

/-- 非空见证：`n = 2`，曲率 `(1, -1)` 的鞍点模型与曲率 `(1, 2)` 的极小点模型。

    Nonempty witness: `n = 2`, the saddle model with curvature `(1, -1)` and the
    minimum model with curvature `(1, 2)`. -/
def witnessStatement : Prop :=
  let saddle : StationaryModel 2 := ⟨0, 0, ![1, -1]⟩
  let stable : StationaryModel 2 := ⟨0, 0, ![1, 2]⟩
  ForceBalanced saddle ∧
    modeEnergy saddle 1 1 - saddle.level = -(1 / 2) ∧
    ¬ saddle.IsLocalMinimum ∧
    stable.IsPositiveDefinite ∧
    stable.IsLocalMinimum

end ChemRelation
