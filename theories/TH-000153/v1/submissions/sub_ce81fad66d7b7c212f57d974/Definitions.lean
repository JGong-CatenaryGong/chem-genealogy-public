/-
  TH-000153 — Time-Independent Schrödinger Equation and Stationary States
  Definitions module.

  This module fixes the formal model of the theory card.

  * `reducedPlanck C` is the reduced Planck constant `ħ = h / (2π)` obtained from
    the shared kernel interface `ChemLean.Kernel.PhysicalConstants`.
  * `kineticCoefficient C m = -ħ²/(2m)` is the coefficient of the second
    derivative in the one-dimensional Hamiltonian.
  * `spatialHamiltonian C m V ψ = -ħ²(2m)⁻¹ ψ'' + V·ψ` is the action of the
    time-independent Hamiltonian `Ĥ = -ħ²(2m)⁻¹ d²/dx² + V(x)` on a wavefunction
    `ψ : ℝ → ℂ`, applied pointwise.
  * `TISEEigen C m V ψ E` records the time-independent Schrödinger equation
    `Ĥψ = Eψ`.
  * `phase C E t = e^{-iEt/ħ}` is the stationary phase factor and
    `stationaryWavefunction C E ψ x t = ψ(x)·e^{-iEt/ħ}` is the stationary state.
  * `density Ψ x t = |Ψ(x,t)|²` is the probability density.
  * `SolvesTDSE C m V Ψ` records the time-dependent Schrödinger equation
    `iħ ∂ₜΨ = ĤΨ` for a time-independent potential.
  * `Admissible bc ψ` collects the card's admissibility requirements:
    single-valued, continuous, square integrable on `ℝ`, and satisfying the
    model-specific boundary condition `bc`.
  * `AllowedEnergy C m V bc E` says that `E` is an allowed energy, i.e. that an
    admissible eigenfunction with energy `E` exists.

  The wavefunction is a function `ℝ → ℂ`, so single-valuedness is automatic;
  `singleValued_iff` records this explicitly.  The boundary condition is a
  parameter `bc`, because the card does not fix a particular boundary condition
  (it depends on the physical model).  Square integrability is the genuine
  Mathlib notion `MeasureTheory.Integrable (fun x => ‖ψ x‖²)` with respect to
  Lebesgue measure on `ℝ`.

  理论卡 TH-000153 —— 定态 Schrödinger 方程与定态，定义模块。

  本模块固定理论卡的形式化模型。

  * `reducedPlanck C` 是由共享 kernel 接口 `ChemLean.Kernel.PhysicalConstants`
    给出的约化 Planck 常量 `ħ = h / (2π)`。
  * `kineticCoefficient C m = -ħ²/(2m)` 是一维 Hamilton 量中二阶导数的系数。
  * `spatialHamiltonian C m V ψ = -ħ²(2m)⁻¹ ψ'' + V·ψ` 是不含时 Hamilton 量
    `Ĥ = -ħ²(2m)⁻¹ d²/dx² + V(x)` 对波函数 `ψ : ℝ → ℂ` 的逐点作用。
  * `TISEEigen C m V ψ E` 记录定态 Schrödinger 方程 `Ĥψ = Eψ`。
  * `phase C E t = e^{-iEt/ħ}` 是定态相位因子，
    `stationaryWavefunction C E ψ x t = ψ(x)·e^{-iEt/ħ}` 是定态波函数。
  * `density Ψ x t = |Ψ(x,t)|²` 是概率密度。
  * `SolvesTDSE C m V Ψ` 记录不含时势场下的含时 Schrödinger 方程
    `iħ ∂ₜΨ = ĤΨ`。
  * `Admissible bc ψ` 汇集理论卡要求的许可条件：单值、连续、在 `ℝ` 上平方可积，
    并满足模型相关的边界条件 `bc`。
  * `AllowedEnergy C m V bc E` 表示 `E` 是许可能量，即存在能量为 `E` 的许可
    本征函数。

  波函数是函数 `ℝ → ℂ`，因此单值性自动成立；`singleValued_iff` 明确记录这一点。
  边界条件作为参数 `bc` 给出，因为理论卡并未固定某个具体边界条件（它依赖于
  物理模型）。平方可积性采用 Mathlib 的真实概念
  `MeasureTheory.Integrable (fun x => ‖ψ x‖²)`，关于 `ℝ` 上的 Lebesgue 测度。
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ChemLean.Kernel.Units

set_option autoImplicit false

noncomputable section

namespace TISE

/-- The reduced Planck constant `ħ = h / (2π)`, obtained from the shared kernel
`PhysicalConstants` interface.

由共享 kernel 的 `PhysicalConstants` 接口给出的约化 Planck 常量
`ħ = h / (2π)`。 -/
def reducedPlanck (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

theorem reducedPlanck_pos (C : ChemLean.Kernel.PhysicalConstants) : 0 < reducedPlanck C := by
  unfold reducedPlanck
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_pos C.h_pos hpi

theorem reducedPlanck_ne_zero (C : ChemLean.Kernel.PhysicalConstants) : reducedPlanck C ≠ 0 :=
  ne_of_gt (reducedPlanck_pos C)

/-- The kinetic coefficient `-ħ²/(2m)` of the one-dimensional Hamiltonian.

一维 Hamilton 量的动能系数 `-ħ²/(2m)`。 -/
def kineticCoefficient (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) : ℝ :=
  -(reducedPlanck C) ^ 2 / (2 * m)

/-- The time-independent Schrödinger Hamiltonian
`Ĥψ = -ħ²(2m)⁻¹ ψ'' + V·ψ`, applied pointwise.

不含时 Schrödinger Hamilton 量 `Ĥψ = -ħ²(2m)⁻¹ ψ'' + V·ψ` 的逐点作用。 -/
def spatialHamiltonian (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) (V : ℝ → ℝ)
    (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (kineticCoefficient C m : ℂ) * deriv (deriv ψ) x + (V x : ℂ) * ψ x

/-- `ψ` is an eigenfunction of the time-independent Schrödinger equation with
energy `E`: `Ĥψ = Eψ` at every point.

`ψ` 是能量为 `E` 的定态 Schrödinger 方程本征函数：逐点满足 `Ĥψ = Eψ`。 -/
def TISEEigen (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) (V : ℝ → ℝ)
    (ψ : ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ x : ℝ, spatialHamiltonian C m V ψ x = (E : ℂ) * ψ x

/-- The stationary phase factor `e^{-iEt/ħ}`.

定态相位因子 `e^{-iEt/ħ}`。 -/
def phase (C : ChemLean.Kernel.PhysicalConstants) (E : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-((E : ℂ) * (↑t : ℂ) / (↑(reducedPlanck C) : ℂ)) * Complex.I)

/-- The stationary state `Ψ(x,t) = ψ(x)·e^{-iEt/ħ}`.

定态波函数 `Ψ(x,t) = ψ(x)·e^{-iEt/ħ}`。 -/
def stationaryWavefunction (C : ChemLean.Kernel.PhysicalConstants) (E : ℝ)
    (ψ : ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x t => ψ x * phase C E t

/-- The probability density `|Ψ(x,t)|²`.

概率密度 `|Ψ(x,t)|²`。 -/
def density (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  Complex.normSq (Ψ x t)

/-- The time-dependent Schrödinger equation `iħ ∂ₜΨ = ĤΨ` for a time-independent
potential `V`.

不含时势场 `V` 下的含时 Schrödinger 方程 `iħ ∂ₜΨ = ĤΨ`。 -/
def SolvesTDSE (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) (V : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    Complex.I * (reducedPlanck C : ℂ) * deriv (fun s => Ψ x s) t =
      spatialHamiltonian C m V (fun y => Ψ y t) x

/-- Single-valuedness of a wavefunction: at every point the value is unique.
For a function `ℝ → ℂ` this is automatic.

波函数的单值性：每一点的取值唯一。对函数 `ℝ → ℂ` 这是自动成立的。 -/
def SingleValued (ψ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, ∃! z : ℂ, ψ x = z

theorem singleValued_iff (ψ : ℝ → ℂ) : SingleValued ψ := by
  intro x
  exact ⟨ψ x, rfl, fun z hz => hz.symm⟩

/-- Admissibility of a bound-state wavefunction, in the sense of the theory card:
single-valued, continuous, square integrable on `ℝ`, and satisfying the
model-specific boundary condition `bc`.

束缚态波函数的许可性（按理论卡）：单值、连续、在 `ℝ` 上平方可积，并满足模型
相关的边界条件 `bc`。 -/
structure Admissible (bc : (ℝ → ℂ) → Prop) (ψ : ℝ → ℂ) : Prop where
  single_valued : SingleValued ψ
  continuous : Continuous ψ
  square_integrable : MeasureTheory.Integrable (fun x : ℝ => ‖ψ x‖ ^ 2)
  boundary : bc ψ

/-- A genuine eigenfunction: a non-zero solution of the time-independent
Schrödinger equation.  The non-vanishing condition excludes the trivial zero
solution, which would otherwise make every `E` an eigenvalue.

真正的本征函数：定态 Schrödinger 方程的非零解。非零条件排除平凡零解，否则
任何 `E` 都会成为本征值。 -/
def Eigenfunction (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) (V : ℝ → ℝ)
    (ψ : ℝ → ℂ) (E : ℝ) : Prop :=
  TISEEigen C m V ψ E ∧ ψ ≠ 0

/-- `E` is an allowed energy: there exists an admissible eigenfunction of the
time-independent Schrödinger equation with energy `E`.

`E` 是许可能量：存在能量为 `E` 的定态 Schrödinger 方程许可本征函数。 -/
def AllowedEnergy (C : ChemLean.Kernel.PhysicalConstants) (m : ℝ) (V : ℝ → ℝ)
    (bc : (ℝ → ℂ) → Prop) (E : ℝ) : Prop :=
  ∃ ψ : ℝ → ℂ, Admissible bc ψ ∧ Eigenfunction C m V ψ E

end TISE
