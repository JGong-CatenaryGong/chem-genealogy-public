/-
  Theory TH-000167 — Noether's Theorem and Conserved Charges from Continuous Symmetry
  Statements module: the theory card's assertions as machine-checked theorems.

  理论卡 TH-000167 —— Noether 定理与连续对称性对应的守恒荷
  陈述模块：理论卡断言作为机器可检验定理。

  Mapping from the card to Lean declarations:

  * "For a differentiable action `S[q] = ∫ L(q, q̇, t) dt`, suppose that a
    time-independent infinitesimal transformation `q_i ↦ q_i + ε X_i(q)`
    leaves the action invariant to first order, with
    `q̇_i ↦ q̇_i + ε Ẋ_i(q)` and vanishing boundary terms. Then
    `Q = Σ_i (∂L/∂q̇_i) X_i(q)` is conserved along every solution of the
    Euler–Lagrange equations." → `card_noether_charge_conserved`.
  * "Energy, momentum and angular momentum conservation have the same origin"
    → the translation special case `card_translation_momentum_conserved`.
  * "The theorem requires continuous differentiability of `L` and the
    variational symmetry, not merely invariance at isolated points."
    → the explicit differentiability hypotheses `hLq`, `hLv`, `hX`, `hq` in
    `card_noether_charge_conserved`, and the non-vacuity checks
    `card_free_particle_charge`, `card_linear_potential_no_translation`.
  * "Gauge and discrete symmetries require separate treatments." → this is a
    non-claim; the formalization only covers continuous infinitesimal
    variational symmetries.

  与理论卡的映射：

  * “对可微作用量 `S[q] = ∫ L(q, q̇, t) dt`，设不含时无穷小变换
    `q_i ↦ q_i + ε X_i(q)` 使作用量在一阶近似下不变，同时
    `q̇_i ↦ q̇_i + ε Ẋ_i(q)` 且边界项为零。则在 Euler–Lagrange 方程的每个解上
    `Q = Σ_i (∂L/∂q̇_i) X_i(q)` 守恒。” → `card_noether_charge_conserved`。
  * “能量、动量与角动量守恒具有共同来源” → 平移特例
    `card_translation_momentum_conserved`。
  * “该定理要求 `L` 及变分对称性连续可微，而不是仅要求 Lagrange 密度在孤立点
    上不变。” → `card_noether_charge_conserved` 中的显式可微假设
    `hLq`、`hLv`、`hX`、`hq`，以及非空性检查
    `card_free_particle_charge`、`card_linear_potential_no_translation`。
  * “规范对称性和离散对称性需另行处理。” → 这是非声明；本形式化只覆盖连续
    无穷小变分对称性。
-/
import Proofs

namespace NOETHER

open scoped BigOperators
open Finset

noncomputable section

set_option linter.unusedVariables false

/-- **Card statement (Noether charge conservation).**  For a differentiable
Lagrangian, a differentiable trajectory satisfying the Euler–Lagrange
equations, and a differentiable infinitesimal variational symmetry `X` of the
action, the charge `Q = Σ_i (∂L/∂q̇_i) X_i(q)` has zero time derivative.

**卡片陈述（Noether 荷守恒）。** 对可微拉格朗日量、满足 Euler–Lagrange 方程的
可微轨道，以及作用量的可微无穷小变分对称性 `X`，荷
`Q = Σ_i (∂L/∂q̇_i) X_i(q)` 的时间导数为零。 -/
theorem card_noether_charge_conserved (n : ℕ) (L : Cfg n → Cfg n → ℝ → ℝ)
    (X : Cfg n → Cfg n) (q v : ℝ → Cfg n)
    (hLq : ∀ t, DifferentiableAt ℝ (fun x : Cfg n => L x (v t) t) (q t))
    (hLv : ∀ t, DifferentiableAt ℝ (fun y : Cfg n => L (q t) y t) (v t))
    (hEL : EulerLagrange L q v)
    (hsym : InfinitesimalSymmetry L X)
    (hX : ∀ t, HasFDerivAt X (fderiv ℝ X (q t)) (q t))
    (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => NoetherCharge L X (q s) (v s) s) 0 t :=
  noether_charge_conserved n L X q v hLq hLv hEL hsym hX hq t

/-- **Card statement (translation/momentum).**  If the `q`-partials of the
Lagrangian vanish identically, the constant generator is a variational
symmetry and the total canonical momentum is conserved.

**卡片陈述（平移/动量）。** 若拉格朗日量的 `q` 偏导数恒为零，则常值生成元是
变分对称性，总正则动量守恒。 -/
theorem card_translation_momentum_conserved (n : ℕ) (L : Cfg n → Cfg n → ℝ → ℝ)
    (q v : ℝ → Cfg n)
    (hLq : ∀ t, DifferentiableAt ℝ (fun x : Cfg n => L x (v t) t) (q t))
    (hLv : ∀ t, DifferentiableAt ℝ (fun y : Cfg n => L (q t) y t) (v t))
    (hEL : EulerLagrange L q v)
    (htrans : ∀ q v t, ∑ i, partialQ L q v t i = 0)
    (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => totalMomentum L (q s) (v s) s) 0 t :=
  translation_symmetry_momentum_conserved n L q v hLq hLv hEL htrans hq t

/-- **Card check (non-vacuity).**  The free Lagrangian and a straight-line
trajectory instantiate the theorem with a conserved charge.

**卡片检查（非空性）。** 自由拉格朗日量与直线轨道实例化该定理并给出守恒荷。 -/
theorem card_free_particle_charge (n : ℕ) (p u : Cfg n) (t : ℝ) :
    HasDerivAt (fun s => NoetherCharge FreeLagrangian (constantGenerator (1 : Cfg n))
        (p + s • u) u s) 0 t :=
  free_particle_charge_conserved n p u t

/-- **Card check (symmetry is a genuine hypothesis).**  A linear potential
with nonzero total slope is not translation invariant.

**卡片检查（对称性是真正假设）。** 总斜率非零的线性势不具有平移不变性。 -/
theorem card_linear_potential_no_translation (n : ℕ) (a : Cfg n)
    (ha : (∑ i, a i) ≠ 0) :
    ¬ InfinitesimalSymmetry (LinearPotentialLagrangian a) (constantGenerator (1 : Cfg n)) :=
  linear_potential_breaks_translation n a ha

end

end NOETHER
