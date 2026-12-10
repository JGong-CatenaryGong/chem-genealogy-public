/-
  TH-000110 — Euler homogeneity and the Gibbs–Duhem equation.

  Definitions module.  A homogeneous extensive phase is encoded on the
  state space `State N = ℝ × ℝ × (Fin N → ℝ)` of (entropy, volume, amounts).
  Homogeneity of degree one is `U (λ • x) = λ * U x` for `λ > 0`; the Gibbs
  relation enters as the derivative of `U` along the ray `λ ↦ λ • x` at
  `λ = 1`, whose value is `T S − p V + Σ_i μ_i n_i`.  The Euler identity, the
  Gibbs free energy `G = Σ_i μ_i n_i`, and the Gibbs–Duhem equation are then
  theorems, not definitions.

  理论卡 TH-000110 —— Euler 齐次关系与 Gibbs–Duhem 方程。
  定义模块。状态空间为 `(S, V, n)`；一次齐次性写成 `U (λ • x) = λ * U x`；
  Gibbs 关系作为沿射线的导数在 `λ = 1` 处的取值 `T S − p V + Σ μ n` 进入。
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EulerGD

open ChemLean.Kernel
open scoped BigOperators

/-- Thermodynamic state of a single homogeneous phase: entropy, volume and the
amounts of `N` components.

  单一均匀相的热力学状态：熵、体积与 `N` 个组分的物质的量。 -/
abbrev State (N : ℕ) : Type := ℝ × ℝ × (Fin N → ℝ)

/-- Entropy coordinate `S`. -/
def entropy {N : ℕ} (x : State N) : ℝ := x.1

/-- Volume coordinate `V`. -/
def volume {N : ℕ} (x : State N) : ℝ := x.2.1

/-- Amount coordinate `n i`. -/
def amount {N : ℕ} (i : Fin N) (x : State N) : ℝ := x.2.2 i

/-- Internal energy is homogeneous of degree one in `(S, V, n)`.

  内能对 `(S, V, n)` 是一次齐次函数。 -/
def HomogeneousOne {E : Type*} [AddCommGroup E] [Module ℝ E] (U : E → ℝ) : Prop :=
  ∀ (lam : ℝ), 0 < lam → ∀ x : E, U (lam • x) = lam * U x

/-- The Euler right-hand side `T S − p V + Σ_i μ_i n_i`. -/
noncomputable def eulerRHS {N : ℕ} (T p : State N → ℝ) (mu : Fin N → State N → ℝ)
    (x : State N) : ℝ :=
  T x * entropy x - p x * volume x + ∑ i, mu i x * amount i x

/-- The Gibbs–Duhem combination `S dT − V dp + Σ_i n_i dμ_i` along a path. -/
noncomputable def gibbsDuhemForm {N : ℕ} (S V : ℝ → ℝ) (n : Fin N → ℝ → ℝ)
    (Tdot pdot : ℝ) (muDot : Fin N → ℝ) (t : ℝ) : ℝ :=
  S t * Tdot - V t * pdot + ∑ i, n i t * muDot i

/-- The Euler identity along a path: `U(t) = T S − p V + Σ μ_i n_i` at each `t`. -/
noncomputable def pathEulerRHS {N : ℕ} (T p S V : ℝ → ℝ) (mu n : Fin N → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  T t * S t - p t * V t + ∑ i, mu i t * n i t

end EulerGD
