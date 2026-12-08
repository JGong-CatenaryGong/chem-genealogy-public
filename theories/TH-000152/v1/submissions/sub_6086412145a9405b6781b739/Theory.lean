/-
  TH-000152 — Time-Dependent Schrödinger Equation and Unitary Evolution
  Root module.

  The theory card states the time-dependent Schrödinger equation
  `iħ ∂Ψ/∂t = ĤΨ` for a square-integrable one-dimensional state, with the
  Hamiltonian `Ĥ = -ħ²(2m)⁻¹ ∂²/∂x² + V(x,t)`.  For a self-adjoint,
  time-independent `Ĥ` the solution is `Ψ(t) = e^{-iĤt/ħ}Ψ(0)`, the norm is
  preserved, `d⟨Ĥ⟩/dt = 0`, and stationary states evolve only by a phase.  More
  generally, Hermitian time-dependent Hamiltonians generate unitary evolution,
  so normalization is preserved while observables need not be conserved.
  Boundary conditions and square integrability are required throughout.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: the kernel-derived reduced Planck
    constant `reducedPlanck`, the skew-adjoint generator
    `generator = (-i/ħ) • H`, the exponential evolution operator
    `evolution = exp(t • generator)`, the Schrödinger equation predicate
    `SolvesTDSE`, the observable expectation `energyExpectation`, and the
    unitary-family predicate `IsUnitaryFamily`.
  * `Proofs.lean` proves that the exponential evolution is unitary, preserves
    inner products, norms and superpositions, is a one-parameter group, solves
    the Schrödinger equation, conserves the Hamiltonian expectation, and acts on
    stationary states by the phase `e^{-iεt/ħ}`.  It also proves that every
    differentiable solution for a Hermitian time-dependent Hamiltonian has
    constant norm, `‖Ψ(t)‖ = ‖Ψ(0)‖`.
  * `Statements.lean` states the card-level capstone `tdse_main`, the general
    time-dependent theorem `tdse_time_dependent`, the stationary-phase and
    superposition statements, instantiates the theory on the genuine
    square-integrable space `L²(ℝ, ℂ)`, and provides exact witnesses: a
    time-dependent Hermitian Hamiltonian whose energy expectation changes while
    the norm is preserved, and a stationary state that evolves from `1` to `-1`
    at time `π` when `ħ = 1`.
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  The state space is an abstract complex Hilbert space; the intended
  instance `L²(ℝ, ℂ)` is provided.  The Hamiltonian is a bounded self-adjoint
  operator; Mathlib does not provide the theory of unbounded self-adjoint
  differential operators, so the concrete kinetic-plus-potential operator, its
  domain and boundary conditions are recorded as a premise gap in
  `report.json.premise_gaps`.  No additional physical premise is assumed: `ħ` is
  derived from the shared kernel `PhysicalConstants`, and the only analytic input
  is differentiability of the state family.

  理论卡 TH-000152 —— 含时 Schrödinger 方程与酉演化，根模块。

  理论卡陈述一维平方可积态的含时 Schrödinger 方程
  `iħ ∂Ψ/∂t = ĤΨ`，其中 `Ĥ = -ħ²(2m)⁻¹ ∂²/∂x² + V(x,t)`。对自伴且不含时的 `Ĥ`，
  解为 `Ψ(t) = e^{-iĤt/ħ}Ψ(0)`，范数保持，`d⟨Ĥ⟩/dt = 0`，定态只发生相位演化。
  更一般地，Hermitian 含时 Hamilton 量产生酉演化，故归一化保持而可观测量不必守恒。
  整个演化过程均要求边界条件与平方可积性。

  工件组织如下。

  * `Definitions.lean` 固定模型：由 kernel 导出的约化 Planck 常量
    `reducedPlanck`、反自伴生成元 `generator = (-i/ħ) • H`、指数演化算子
    `evolution = exp(t • generator)`、Schrödinger 方程谓词 `SolvesTDSE`、
    可观测量期望 `energyExpectation` 以及酉族谓词 `IsUnitaryFamily`。
  * `Proofs.lean` 证明指数演化是酉算子，保持内积、范数与态叠加，构成单参数群，
    满足 Schrödinger 方程，保持 Hamilton 量期望，并在定态上表现为相位
    `e^{-iεt/ħ}`。它还证明：对 Hermitian 含时 Hamilton 量，任意可微解的范数恒为
    常数，`‖Ψ(t)‖ = ‖Ψ(0)‖`。
  * `Statements.lean` 陈述卡片级总定理 `tdse_main`、一般含时定理
    `tdse_time_dependent`、定态相位与态叠加陈述，在真正的平方可积空间
    `L²(ℝ, ℂ)` 上实例化本理论，并给出精确见证：一个含时 Hermitian Hamilton 量
    在范数保持的同时能量期望值改变；当 `ħ = 1` 时，定态在时刻 `π` 由 `1` 演化为
    `-1`。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。状态空间取一般复 Hilbert 空间；预期的 `L²(ℝ, ℂ)` 实例已给出。
  Hamilton 量取为有界自伴算子；Mathlib 未提供无界自伴微分算子理论，因此具体的
  动能加势能算子、其定义域与边界条件作为前提缺口记录在
  `report.json.premise_gaps` 中。除此之外不假设额外物理前提：`ħ` 由共享 kernel
  的 `PhysicalConstants` 导出，唯一的分析输入是状态族的可微性。
-/
import Statements
