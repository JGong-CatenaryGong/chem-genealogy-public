/-
  Theory TH-000167 — Noether's Theorem and Conserved Charges from Continuous Symmetry
  Definitions module.

  Theory card (English): For a differentiable action `S[q] = ∫ L(q, q̇, t) dt`,
  a time-independent infinitesimal transformation `q_i ↦ q_i + ε X_i(q)` that
  leaves the action invariant to first order, with `q̇_i ↦ q̇_i + ε Ẋ_i(q)`
  and vanishing boundary terms, yields the conserved charge
  `Q = Σ_i (∂L/∂q̇_i) X_i(q)`: `dQ/dt = 0` along every solution of the
  Euler–Lagrange equations.

  Theory card (Chinese): 对可微作用量 `S[q] = ∫ L(q, q̇, t) dt`，不含时无穷小
  变换 `q_i ↦ q_i + ε X_i(q)` 使作用量在一阶近似下不变，同时
  `q̇_i ↦ q̇_i + ε Ẋ_i(q)` 且边界项为零，则
  `Q = Σ_i (∂L/∂q̇_i) X_i(q)` 在 Euler–Lagrange 方程的每个解上守恒，
  即 `dQ/dt = 0`。

  Formal model.

  * `Cfg n` is the finite-dimensional configuration space `Fin n → ℝ`.
  * `partialQ L q v t i` and `partialV L q v t i` are the Fréchet partial
    derivatives of `L` with respect to `q_i` and `q̇_i`, evaluated on the
    coordinate directions `Pi.single i 1`.
  * `EulerLagrange L q v` says that along the trajectory `q` with velocity
    `v`, the total time derivative of `∂L/∂q̇_i` equals `∂L/∂q_i` for every
    coordinate `i` and every time `t`.  This is the Euler–Lagrange equation
    in first-order (Hamiltonian-like) form.
  * `InfinitesimalSymmetry L X` says that the infinitesimal variation
    `δL = Σ_i (∂L/∂q_i) X_i + Σ_i (∂L/∂q̇_i) (∂X_i/∂q · q̇)` vanishes
    identically.  This is the local, exact-invariance form of the card's
    "action invariant to first order with vanishing boundary terms".
  * `NoetherCharge L X q v t = Σ_i (∂L/∂q̇_i) X_i(q)` is the card's charge
    `Q`.  It may depend on `t` when `L` depends explicitly on `t`.
  * `totalMomentum L q v t = Σ_i ∂L/∂q̇_i` is the charge associated with the
    constant (translation) generator.
  * `FreeLagrangian` and `LinearPotentialLagrangian` are concrete models used
    for non-vacuity checks.

  Units.  Coordinates, velocities and the Lagrangian are carried as real
  numbers.  No physical unit is fixed; in SI, `q_i` would be a generalized
  coordinate, `q̇_i` its time derivative, `L` an energy, and `Q` the conjugate
  momentum times the generator.  The theorem is a differential identity, so
  the unit of `Q` is the product of the units of `∂L/∂q̇_i` and `X_i`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

namespace NOETHER

open scoped BigOperators
open Finset

noncomputable section

set_option linter.unusedVariables false

/-- Finite-dimensional configuration space `Fin n → ℝ`.
    有限维位形空间 `Fin n → ℝ`。 -/
abbrev Cfg (n : ℕ) : Type := Fin n → ℝ

/-- Partial derivative `∂L/∂q_i` at `(q, v, t)`, represented by the Fréchet
derivative in the coordinate direction `Pi.single i 1`.
    `(q, v, t)` 处对 `q_i` 的偏导数 `∂L/∂q_i`，用坐标方向
    `Pi.single i 1` 上的 Fréchet 导数表示。 -/
def partialQ (L : Cfg n → Cfg n → ℝ → ℝ) (q v : Cfg n) (t : ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ (fun x : Cfg n => L x v t) q (Pi.single i 1)

/-- Partial derivative `∂L/∂q̇_i` at `(q, v, t)`, represented by the Fréchet
derivative in the coordinate direction `Pi.single i 1`.
    `(q, v, t)` 处对 `q̇_i` 的偏导数 `∂L/∂q̇_i`，用坐标方向
    `Pi.single i 1` 上的 Fréchet 导数表示。 -/
def partialV (L : Cfg n → Cfg n → ℝ → ℝ) (q v : Cfg n) (t : ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ (fun y : Cfg n => L q y t) v (Pi.single i 1)

/-- The Noether charge `Q = Σ_i (∂L/∂q̇_i) X_i(q)`.
    Noether 荷 `Q = Σ_i (∂L/∂q̇_i) X_i(q)`。 -/
def NoetherCharge (L : Cfg n → Cfg n → ℝ → ℝ) (X : Cfg n → Cfg n)
    (q v : Cfg n) (t : ℝ) : ℝ :=
  ∑ i, partialV L q v t i * X q i

/-- Total canonical momentum `Σ_i ∂L/∂q̇_i`, the charge of a translation.
    总正则动量 `Σ_i ∂L/∂q̇_i`，即平移对称性对应的荷。 -/
def totalMomentum (L : Cfg n → Cfg n → ℝ → ℝ) (q v : Cfg n) (t : ℝ) : ℝ :=
  ∑ i, partialV L q v t i

/-- The constant infinitesimal generator `q ↦ q + ε c`.
    常值无穷小生成元 `q ↦ q + ε c`。 -/
def constantGenerator (c : Cfg n) : Cfg n → Cfg n := fun _ => c

/-- Euler–Lagrange equations in first-order form: for every coordinate `i`
and every time `t`, the total time derivative of `∂L/∂q̇_i` along the
trajectory equals `∂L/∂q_i`.
    Euler–Lagrange 方程的一阶形式：对每个坐标 `i` 与每个时刻 `t`，沿轨道的
    `∂L/∂q̇_i` 的全时间导数等于 `∂L/∂q_i`。 -/
def EulerLagrange (L : Cfg n → Cfg n → ℝ → ℝ) (q v : ℝ → Cfg n) : Prop :=
  ∀ t i, HasDerivAt (fun s => partialV L (q s) (v s) s i) (partialQ L (q t) (v t) t i) t

/-- Exact infinitesimal invariance of the Lagrangian under the generator `X`:
`δL = Σ_i (∂L/∂q_i) X_i + Σ_i (∂L/∂q̇_i) (∂X_i/∂q · q̇) = 0` for all
`(q, v, t)`.  This is the local form of "the action is invariant to first
order with vanishing boundary terms".
    拉格朗日量在生成元 `X` 下的精确无穷小不变性：
    对所有 `(q, v, t)`，`δL = Σ_i (∂L/∂q_i) X_i
    + Σ_i (∂L/∂q̇_i) (∂X_i/∂q · q̇) = 0`。这是“作用量在一阶近似下不变且
    边界项为零”的局部形式。 -/
def InfinitesimalSymmetry (L : Cfg n → Cfg n → ℝ → ℝ) (X : Cfg n → Cfg n) : Prop :=
  ∀ q v t, (∑ i, partialQ L q v t i * X q i)
    + (∑ i, partialV L q v t i * (fderiv ℝ X q v i)) = 0

/-- Free particle Lagrangian `L = Σ_i q̇_i²` (mass `2` in these units).
    自由粒子拉格朗日量 `L = Σ_i q̇_i²`（在此单位下质量为 `2`）。 -/
def FreeLagrangian : Cfg n → Cfg n → ℝ → ℝ := fun _ v _ => ∑ j, (v j)^2

/-- Linear potential Lagrangian `L = Σ_i a_i q_i`, used to show that a
potential can break translation invariance.
    线性势拉格朗日量 `L = Σ_i a_i q_i`，用于说明势场可以破坏平移不变性。 -/
def LinearPotentialLagrangian (a : Cfg n) : Cfg n → Cfg n → ℝ → ℝ :=
  fun q _ _ => ∑ i, a i * q i

end

end NOETHER
