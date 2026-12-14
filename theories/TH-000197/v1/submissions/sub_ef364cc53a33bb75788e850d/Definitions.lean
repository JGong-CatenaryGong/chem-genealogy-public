/-
  Definitions for TH-000197: Classical Equipartition for Independent Quadratic
  Degrees.

  TH-000197 定义层：独立二次自由度的经典能量均分。
  本文件只声明与理论卡直接对应的经典正则系综、单/多独立二次模式以及摩尔热容
  所用到的概念，不引入任何物理桥前提或公理。
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
open ChemLean.Kernel
open scoped BigOperators

namespace EQUIPART

/-- Inverse temperature `β = (k_B T)⁻¹`. / 逆温度 `β = (k_B T)⁻¹`。 -/
noncomputable def inverseTemperature (kB T : ℝ) : ℝ :=
  1 / (kB * T)

/-- Hamiltonian of a single unconstrained quadratic coordinate `q` plus a bath
    `H_0(z')` independent of `q`: `H(z', q) = H_0(z') + a q²`.
    单自由度二次坐标与不依赖 `q` 的环境部分：`H(z', q) = H_0(z') + a q²`。 -/
noncomputable def singleModeHamiltonian {α : Type*} (H0 : α → ℝ) (a : ℝ)
    (z : α × ℝ) : ℝ :=
  H0 z.1 + a * z.2 ^ 2

/-- Observable of the single quadratic contribution `a q²`. / 单个二次贡献观测量 `a q²`。 -/
noncomputable def quadraticEnergyContribution {α : Type*} (a : ℝ)
    (z : α × ℝ) : ℝ :=
  a * z.2 ^ 2

/-- Canonical partition function on a general phase space with reference
    measure `ν`: `Z = ∫ exp(-β H) dν`.
    一般相空间（参考测度 `ν`）上的经典正则配分函数 `Z = ∫ exp(-β H) dν`。 -/
noncomputable def canonicalPartitionOn {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (β : ℝ) (H : X → ℝ) : ℝ :=
  ∫ z : X, Real.exp (-(β * H z)) ∂ν

/-- Classical canonical expectation `⟨A⟩ = (∫ A exp(-β H) dν) / (∫ exp(-β H) dν)`.
    经典正则期望 `⟨A⟩ = (∫ A exp(-β H) dν) / (∫ exp(-β H) dν)`。 -/
noncomputable def canonicalExpectationOn {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (β : ℝ) (H A : X → ℝ) : ℝ :=
  (∫ z : X, A z * Real.exp (-(β * H z)) ∂ν) / canonicalPartitionOn ν β H

/-- Canonical partition function for a phase space `α × ℝ` with the factorized
    measure `μ × dq` required by the single-mode statement.
    单模式相位空间 `α × ℝ` 上按卡面要求分解为 `μ × dq` 的正则配分函数。 -/
noncomputable def canonicalPartition {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : ℝ) (H : α × ℝ → ℝ) : ℝ :=
  canonicalPartitionOn (μ.prod (volume : Measure ℝ)) β H

/-- Canonical expectation on `α × ℝ` with factorized measure `μ × dq`.
    在分解测度 `μ × dq` 的 `α × ℝ` 上的正则期望。 -/
noncomputable def canonicalExpectation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : ℝ) (H A : α × ℝ → ℝ) : ℝ :=
  canonicalExpectationOn (μ.prod (volume : Measure ℝ)) β H A

/-- Hamiltonian of `N` independent unconstrained quadratic modes with
    coefficients `a i > 0` and bath `H_0(z')`:
    `H(z', q) = H_0(z') + ∑ i, a i * q i ^ 2`.
    `N` 个独立无约束二次模式（系数 `a i > 0`）加环境部分的哈密顿量。 -/
noncomputable def multiModeHamiltonian {α : Type*} {N : ℕ} (H0 : α → ℝ)
    (a : Fin N → ℝ) (z : α × (Fin N → ℝ)) : ℝ :=
  H0 z.1 + ∑ i, a i * z.2 i ^ 2

/-- Observable of the sum of quadratic contributions `∑ i, a i * q i ^ 2`.
    `N` 个二次贡献之和的观测量。 -/
noncomputable def multiModeQuadraticEnergy {α : Type*} {N : ℕ} (a : Fin N → ℝ)
    (z : α × (Fin N → ℝ)) : ℝ :=
  ∑ i, a i * z.2 i ^ 2

/-- Canonical expectation for `N` independent quadratic modes on
    `α × (Fin N → ℝ)` with measure `μ × (dq)^N`.
    `N` 个独立二次模式在 `α × (Fin N → ℝ)` 上以 `μ × (dq)^N` 为测度的正则期望。 -/
noncomputable def multiCanonicalExpectation {α : Type*} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) (β : ℝ) (H A : α × (Fin N → ℝ) → ℝ) : ℝ :=
  canonicalExpectationOn
    (μ.prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) β H A

/-- Microscopic thermal average assigned to `N` active quadratic modes per
    molecule: `N k_B T / 2`.
    每个分子 `N` 个活跃二次模式的微观平均能量 `N k_B T / 2`。 -/
noncomputable def microscopicQuadraticEnergy (N : ℕ) (kB T : ℝ) : ℝ :=
  (N : ℝ) * kB * T / 2

/-- Molar internal energy of one mole of molecules carrying `N` quadratic modes
    each, built from `N_A` and the kernel Boltzmann constant `k_B`.
    由 kernel 的 `N_A` 与 `kB` 构造的、每分子含 `N` 个二次模式的摩尔内能。 -/
noncomputable def molarQuadraticInternalEnergy (C : PhysicalConstants)
    (N : ℕ) (T : ℝ) : ℝ :=
  C.NA * microscopicQuadraticEnergy N C.kB T

/-- Molar heat capacity at constant volume, defined as the temperature
    derivative of the molar quadratic internal energy.
    定容摩尔热容：摩尔二次内能对温度的导数。 -/
noncomputable def molarHeatCapacityCV (C : PhysicalConstants)
    (N : ℕ) (T : ℝ) : ℝ :=
  deriv (fun τ : ℝ => molarQuadraticInternalEnergy C N τ) T

end EQUIPART
