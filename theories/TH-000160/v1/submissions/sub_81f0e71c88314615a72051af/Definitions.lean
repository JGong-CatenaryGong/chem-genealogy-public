/-
TH-000160 (VIR) — 齐次势的 Virial 定理 / Virial Theorem for Homogeneous Potentials.

本模块给出共享定义 / Shared definitions of the artifact:

* `VIR.IsHomogeneous n V` — 齐次势: 对任意 `λ > 0` 与任意 `x`, `V (λ • x) = λ ^ n * V x`.
  Homogeneity of degree `n`; the exponent is an integer `n : ℤ` so that the
  Coulomb case `n = -1` and the harmonic case `n = 2` of the theory card both fit.
* `VIR.StateWeights` — 归一化有限系综权重 `p_i ≥ 0`, `∑ p_i = 1`
  (normalized finite-ensemble weights representing the position distribution of
  a stationary state).
* `VIR.meanValue` — 权重平均 `⟨A⟩ = ∑ p_i A_i`.
* `VIR.kineticEnergy` — `⟨T⟩ = ∑ p_i (m v_i ^ 2 / 2)`, where `v_i` is the speed
  `|p_i| / m` of configuration `i`.
* `VIR.potentialEnergy` — `⟨V⟩ = ∑ p_i V(x_i)`.
* `VIR.totalEnergy` — `E = ⟨T⟩ + ⟨V⟩`.
* `VIR.scaledPosition` / `VIR.scaledSpeed` — 标度路径 `x ↦ λ x`, `v ↦ λ⁻¹ v`
  (the one-parameter scaling family used in the virial argument).
* `VIR.virialProfile` — 标度路径上的平均能量 `λ ↦ λ^(-2) ⟨T⟩ + λ^n ⟨V⟩`.
* `VIR.IsStationaryScale` / `VIR.IsScaleMinimum` — 标度路径在 `λ = 1` 处的驻定性
  (exact-eigenstate condition) 与变分极小性 (variational condition).
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace VIR

open scoped BigOperators

/-- Unit / reference convention recorded with the kernel `QuantityConvention` type.
    能量一律以 coherent SI (J) 的数值实数表示，参考态为“精确本征态的期望值”。-/
def virialConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "⟨T⟩, ⟨V⟩, E"
    unit := "coherent SI (J)"
    reference := "expectation values in an exact stationary eigenstate, energy origin E = 0" }

/-- 齐次势：`V` 关于标度 `λ > 0` 是 `n` 次齐次的。
    A potential `V` is homogeneous of degree `n` if `V (λ • x) = λ ^ n * V x`
    for every `λ > 0` and every configuration `x`. -/
def IsHomogeneous {E : Type*} [SMul ℝ E] (n : ℤ) (V : E → ℝ) : Prop :=
  ∀ (lam : ℝ), 0 < lam → ∀ x : E, V (lam • x) = lam ^ n * V x

/-- 归一化的有限系综权重：非负且求和为一。
    Normalized finite-ensemble weights: nonnegative and summing to one. -/
structure StateWeights (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1

namespace StateWeights

variable {ι : Type*} [Fintype ι]

/-- 常量的平均等于该常量（归一化权重的直接推论）。-/
theorem meanValue_const (S : StateWeights ι) (c : ℝ) :
    (∑ i, S.weight i * c) = c := by
  rw [← Finset.sum_mul, S.weight_sum, one_mul]

end StateWeights

/-- 权重平均 `⟨A⟩ = ∑ p_i A_i`（`w` 为归一化权重）。
    Weighted mean `⟨A⟩ = ∑ p_i A_i` for a normalized weight family `w`. -/
noncomputable def meanValue {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → ℝ) : ℝ :=
  ∑ i, w i * A i

/-- 平均动能 `⟨T⟩ = ∑ p_i (m v_i ^ 2 / 2)`，`v_i` 为构型 `i` 的速率（动量大小除质量）。
    Mean kinetic energy `⟨T⟩ = ∑ p_i (m v_i ^ 2 / 2)`, with `v_i` the speed of
    configuration `i`. -/
noncomputable def kineticEnergy {ι : Type*} [Fintype ι] (w : ι → ℝ) (mass : ℝ) (speed : ι → ℝ) : ℝ :=
  ∑ i, w i * (mass * speed i ^ 2 / 2)

/-- 平均势能 `⟨V⟩ = ∑ p_i V(x_i)`。
    Mean potential energy `⟨V⟩ = ∑ p_i V(x_i)`. -/
noncomputable def potentialEnergy {ι : Type*} [Fintype ι] {E : Type*} (w : ι → ℝ) (V : E → ℝ)
    (pos : ι → E) : ℝ :=
  ∑ i, w i * V (pos i)

/-- 总平均能量 `E = ⟨T⟩ + ⟨V⟩`。
    Total mean energy `E = ⟨T⟩ + ⟨V⟩`. -/
noncomputable def totalEnergy {ι : Type*} [Fintype ι] {E : Type*} (w : ι → ℝ) (mass : ℝ)
    (speed : ι → ℝ) (V : E → ℝ) (pos : ι → E) : ℝ :=
  kineticEnergy w mass speed + potentialEnergy w V pos

/-- 标度后的位形 `x_i ↦ λ x_i`。
    The scaled configuration `x_i ↦ λ x_i`. -/
def scaledPosition {ι : Type*} {E : Type*} [SMul ℝ E] (lam : ℝ) (pos : ι → E) : ι → E :=
  fun i => lam • pos i

/-- 标度后的速率 `v_i ↦ λ⁻¹ v_i`（位形放大时动量按 `λ⁻¹` 收缩）。
    The scaled speed `v_i ↦ λ⁻¹ v_i`: dilating the configuration contracts the
    momentum by `λ⁻¹`. -/
noncomputable def scaledSpeed {ι : Type*} (lam : ℝ) (speed : ι → ℝ) : ι → ℝ :=
  fun i => lam⁻¹ * speed i

/-- 标度路径上的平均能量剖面 `λ ↦ λ^(-2) ⟨T⟩ + λ^n ⟨V⟩`。
    Mean energy along the scaling path, `λ ↦ λ^(-2) ⟨T⟩ + λ^n ⟨V⟩`. -/
noncomputable def virialProfile (n : ℤ) (T V : ℝ) : ℝ → ℝ :=
  fun lam => lam ^ (-2 : ℤ) * T + lam ^ n * V

/-- 标度路径在 `λ = 1` 处的驻定性：精确定态本征态的能量泛函沿标度路径取驻值。
    Stationarity of the scaling path at `λ = 1`: for an exact eigenstate the
    energy functional is stationary along the scaling family. -/
def IsStationaryScale (n : ℤ) (T V : ℝ) : Prop :=
  HasDerivAt (virialProfile n T V) 0 1

/-- 标度路径在 `λ = 1` 处的变分极小性（基态情形）。
    Variational minimality of the scaling path at `λ = 1` (ground-state case). -/
def IsScaleMinimum (n : ℤ) (T V : ℝ) : Prop :=
  IsLocalMin (virialProfile n T V) 1

/-- 整个模型层面的标度驻定性：`λ ↦ E(λ)` 在 `λ = 1` 处导数为零。
    Model-level scale stationarity: the mean energy `λ ↦ E(λ)` along the scaling
    path has vanishing derivative at `λ = 1`. -/
def ScaleStationary {ι : Type*} {E : Type*} [Fintype ι] [SMul ℝ E]
    (w : ι → ℝ) (mass : ℝ) (speed : ι → ℝ) (V : E → ℝ) (pos : ι → E) : Prop :=
  HasDerivAt (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos)) 0 1

/-- 整个模型层面的变分极小性：`λ ↦ E(λ)` 在 `λ = 1` 处取局部极小。
    Model-level variational minimality: `λ ↦ E(λ)` has a local minimum at `λ = 1`. -/
def ScaleMinimal {ι : Type*} {E : Type*} [Fintype ι] [SMul ℝ E]
    (w : ι → ℝ) (mass : ℝ) (speed : ι → ℝ) (V : E → ℝ) (pos : ι → E) : Prop :=
  IsLocalMin (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos)) 1

end VIR
