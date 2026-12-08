/-
  TH-000153 — Time-Independent Schrödinger Equation and Stationary States
  Root module.

  The theory card states: for a time-independent potential `V`, writing
  `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` reduces the time-dependent Schrödinger equation to
  the energy eigenvalue problem `Ĥψ = Eψ` with
  `Ĥ = -ħ²(2m)⁻¹ d²/dx² + V(x)`.  Admissible bound-state solutions must be
  single-valued, continuous and square integrable, with the appropriate boundary
  conditions.  For a stationary eigenstate `ψₙ`, `Ψₙ(x,t) = ψₙ(x)e^{-iEₙt/ħ}` and
  `|Ψₙ(x,t)|² = |ψₙ(x)|²`, so the probability density is independent of time.  The
  allowed energies are precisely those `E` for which such an admissible
  eigenfunction exists.  Superpositions of stationary states need not be
  stationary.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: the kernel-derived reduced Planck
    constant `reducedPlanck`, the kinetic coefficient `kineticCoefficient`, the
    pointwise Hamiltonian `spatialHamiltonian`, the eigenvalue predicate
    `TISEEigen`, the stationary phase `phase`, the stationary state
    `stationaryWavefunction`, the probability density `density`, the
    time-dependent equation predicate `SolvesTDSE`, the admissibility predicate
    `Admissible` (single-valued, continuous, square integrable, boundary
    condition `bc`), the genuine eigenfunction predicate `Eigenfunction` and the
    allowed-energy predicate `AllowedEnergy`.
  * `Proofs.lean` proves that the phase has unit modulus and satisfies
    `iħ φ' = Eφ`; that `iħ ∂ₜΨ = ĤΨ` holds for the product ansatz exactly when
    `Ĥψ = Eψ`; that `|Ψ(x,t)|² = |ψ(x)|²` is time independent; that allowed
    energies are the energies of admissible eigenfunctions; and that the
    superposition of the free plane wave `e^{ikx}` and the constant state is not
    a single stationary state, because its density takes the values `4` and `0`
    at different times.
  * `Statements.lean` states the card-level capstone `tise_main`, the
    time-derivative form `stationary_density_deriv_zero`, the allowed-energy
    characterization `allowed_energy_statement`, and the non-stationarity of
    superpositions `superposition_statement`.
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  The wavefunction is a function `ℝ → ℂ`, so single-valuedness is
  automatic (`singleValued_iff`); square integrability is the genuine Mathlib
  notion `MeasureTheory.Integrable (fun x => ‖ψ x‖²)` with respect to Lebesgue
  measure on `ℝ`.  The boundary condition is not fixed by the card and is an
  explicit parameter `bc` of `Admissible`, so every admissibility statement is
  conditional on the model-specific boundary condition; this is recorded in
  `report.json.premise_gaps`.  The Hamiltonian is formalized pointwise with
  Lean's total derivative `deriv` (which is `0` at non-differentiable points);
  for classically twice-differentiable solutions this coincides with the usual
  differential expression.  No self-adjointness or unbounded-operator domain
  theory is needed for the pointwise eigenvalue problem, and none is assumed.
  The reduced Planck constant is derived from the shared kernel
  `PhysicalConstants` interface; no numerical constants are hardcoded.  The
  non-stationarity witness uses continuum (non-normalizable) free-particle
  stationary states; the statement concerns the probability density and does not
  require normalizability.  No further physical premise is assumed.

  理论卡 TH-000153 —— 定态 Schrödinger 方程与定态，根模块。

  理论卡陈述：对不含时势场 `V`，写 `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` 可把含时
  Schrödinger 方程化为能量本征值问题 `Ĥψ = Eψ`，其中
  `Ĥ = -ħ²(2m)⁻¹ d²/dx² + V(x)`。束缚态许可解必须单值、连续且平方可积，并满足
  相应边界条件。对定态本征函数 `ψₙ`，`Ψₙ(x,t) = ψₙ(x)e^{-iEₙt/ħ}` 且
  `|Ψₙ(x,t)|² = |ψₙ(x)|²`，故概率密度不随时间变化。许可能量恰为存在上述许可
  本征函数的那些 `E`。定态的叠加不必仍是定态。

  工件组织如下。

  * `Definitions.lean` 固定模型：由 kernel 导出的约化 Planck 常量
    `reducedPlanck`、动能系数 `kineticCoefficient`、逐点 Hamilton 量
    `spatialHamiltonian`、本征值谓词 `TISEEigen`、定态相位 `phase`、定态波函数
    `stationaryWavefunction`、概率密度 `density`、含时方程谓词 `SolvesTDSE`、
    许可性谓词 `Admissible`（单值、连续、平方可积、边界条件 `bc`）、真正本征
    函数谓词 `Eigenfunction` 以及许可能量谓词 `AllowedEnergy`。
  * `Proofs.lean` 证明：相位模为 1 且满足 `iħ φ' = Eφ`；乘积形式满足
    `iħ ∂ₜΨ = ĤΨ` 当且仅当 `Ĥψ = Eψ`；`|Ψ(x,t)|² = |ψ(x)|²` 与时间无关；
    许可能量是许可本征函数的能量；自由平面波 `e^{ikx}` 与常数态的叠加不是单个
    定态，因为其密度在不同时刻取 `4` 与 `0`。
  * `Statements.lean` 陈述卡片级总定理 `tise_main`、时间导数形式
    `stationary_density_deriv_zero`、许可能量刻画 `allowed_energy_statement`
    以及叠加的非定态性 `superposition_statement`。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。波函数是函数 `ℝ → ℂ`，故单值性自动成立（`singleValued_iff`）；
  平方可积性采用 Mathlib 的真实概念
  `MeasureTheory.Integrable (fun x => ‖ψ x‖²)`，关于 `ℝ` 上的 Lebesgue 测度。
  理论卡未固定边界条件，故边界条件是 `Admissible` 的显式参数 `bc`，所有许可性
  陈述都以模型相关的边界条件为条件；这一点记录在 `report.json.premise_gaps`。
  Hamilton 量以 Lean 的全导数 `deriv`（在不可导点为 `0`）逐点形式化；对经典
  二次可微解，它与通常的微分表达式一致。逐点本征问题无需自伴性或无界算子定义域
  理论，也未作此假设。约化 Planck 常量由共享 kernel 的 `PhysicalConstants`
  接口导出，未硬编码任何数值常量。非定态性见证使用连续谱（不可归一化）的自由
  粒子定态；该陈述只涉及概率密度，不要求可归一化。除此之外不假设额外物理前提。
-/
import Statements
