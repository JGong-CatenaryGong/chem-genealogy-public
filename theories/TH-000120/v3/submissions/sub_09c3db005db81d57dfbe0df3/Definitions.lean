/-
  Theory TH-000120 — RAOULT（理想溶液、Raoult 定律与混合热力学）
  Definitions.lean — model interfaces / 模型接口层

  【中文】本模块定义卡片中的理想溶液与理想蒸气模型：
  * `IdealSolution`：固定 `T`、`p` 下的理想溶液，组元摩尔分数 `x_i ≥ 0`、`∑ x_i = 1`，
    化学势 `μ_i = μ_i^* + R T ln x_i`（`μ_i^*` 为同温同压纯组元 i 的化学势）；
  * `IdealVapor`：理想蒸气，分压 `p_i > 0`、纯组元蒸气压 `p_i^* > 0`，
    化学势 `ν_i = ν_i^* + R T ln (p_i / p_i^*)`（`ν_i^*` 为纯蒸气在 `p_i^*` 处的化学势）；
  * `Mixture`：由纯组元混合形成溶液的物质的量数据 `n_i ≥ 0`、`∑ n_i > 0`，
    摩尔分数 `x_i = n_i / ∑ n_j`，以及混合焓、混合熵、混合 Gibbs 自由能。
  约定 `0 ln 0 = 0` 由 Lean 的 `Real.log 0 = 0` 与乘积 `n_i * Real.log x_i` 自动实现
  （`zero_amount_term`），与卡片一致。

  [English] This module defines the card's ideal-solution and ideal-vapor models:
  * `IdealSolution`: an ideal solution at fixed `T`, `p` with mole fractions `x_i ≥ 0`,
    `∑ x_i = 1`, and chemical potentials `μ_i = μ_i^* + R T ln x_i` (`μ_i^*` is the
    chemical potential of pure component i at the same T and p);
  * `IdealVapor`: an ideal vapor with partial pressures `p_i > 0`, pure-component vapor
    pressures `p_i^* > 0`, and chemical potentials `ν_i = ν_i^* + R T ln (p_i / p_i^*)`
    (`ν_i^*` is the chemical potential of the pure vapor at `p_i^*`);
  * `Mixture`: amounts `n_i ≥ 0`, `∑ n_i > 0` of the pure components mixed to form the
    solution, derived mole fractions `x_i = n_i / ∑ n_j`, and the enthalpy, entropy and
    Gibbs energy of mixing.
  The convention `0 ln 0 = 0` is realized by Lean's `Real.log 0 = 0` together with the
  product `n_i * Real.log x_i` (see `zero_amount_term`), matching the card.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Raoult

open scoped BigOperators
open ChemLean.Kernel

/-- 【中文】理想溶液接口的符号/单位约定。
    [English] Symbol/unit convention of the ideal-solution interface. -/
def solutionConvention : QuantityConvention :=
  { symbol := "μ_i, μ_i^*, x_i, T, p"
    unit := "J/mol; dimensionless; K; Pa"
    reference := "pure component i at the same T and p" }

/-- 【中文】理想蒸气接口的符号/单位约定。
    [English] Symbol/unit convention of the ideal-vapor interface. -/
def vaporConvention : QuantityConvention :=
  { symbol := "ν_i, ν_i^*, p_i, p_i^*, T"
    unit := "J/mol; Pa; K"
    reference := "pure-component vapor at the pure vapor pressure p_i^*" }

/-- 【中文】混合热力学接口的符号/单位约定。
    [English] Symbol/unit convention of the mixing-thermodynamics interface. -/
def mixtureConvention : QuantityConvention :=
  { symbol := "n_i, x_i, R, T, Δ_mix H, Δ_mix S, Δ_mix G"
    unit := "mol; dimensionless; J/(mol·K); K; J"
    reference := "pure unmixed components at the same T and p" }

/-- 【中文】理想溶液化学势的组成依赖：
`idealChemicalPotential μ^* R T x i = μ_i^* + R T ln x_i`。
    [English] Composition dependence of the ideal-solution chemical potential:
`idealChemicalPotential μ^* R T x i = μ_i^* + R T ln x_i`. -/
noncomputable def idealChemicalPotential {ι : Type*} (muStar : ι → ℝ) (R T : ℝ)
    (x : ι → ℝ) (i : ι) : ℝ :=
  muStar i + R * T * Real.log (x i)

/-- 【中文】`x ln x`，其中约定 `0 ln 0 = 0`（Lean 中 `Real.log 0 = 0`）。
    [English] `x ln x`, with the convention `0 ln 0 = 0` (Lean's `Real.log 0 = 0`). -/
noncomputable def xlogx (x : ℝ) : ℝ := x * Real.log x

/-- 【中文】`xlogx 0 = 0`，即卡片约定的 `0 ln 0 = 0`。
    [English] `xlogx 0 = 0`, the card's `0 ln 0 = 0` convention. -/
theorem xlogx_zero : xlogx 0 = 0 := by
  simp [xlogx]

/-- 【中文】恒温恒压下的理想溶液。
    [English] An ideal solution at fixed temperature and pressure. -/
structure IdealSolution (ι : Type*) [Fintype ι] where
  /-- 【中文】气体常数 `R`。 [English] Gas constant `R`. -/
  R : ℝ
  /-- 【中文】温度 `T`。 [English] Temperature `T`. -/
  T : ℝ
  /-- 【中文】总压 `p`（固定；只通过纯组元参考化学势进入模型）。 [English] Total pressure `p` (held fixed; it enters only through the pure-component reference chemical potentials). -/
  p : ℝ
  /-- 【中文】摩尔分数 `x_i`。 [English] Mole fractions `x_i`. -/
  x : ι → ℝ
  /-- 【中文】纯组元化学势 `μ_i^*`（同温同压）。 [English] Pure-component chemical potentials `μ_i^*` (at the same T and p). -/
  muStar : ι → ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  p_pos : 0 < p
  x_nonneg : ∀ i, 0 ≤ x i
  x_sum : ∑ i, x i = 1
  convention : QuantityConvention := solutionConvention

namespace IdealSolution

variable {ι : Type*} [Fintype ι]

/-- 【中文】溶液中组元 `i` 的化学势 `μ_i`。
    [English] Chemical potential `μ_i` of component `i` in the solution. -/
noncomputable def mu (S : IdealSolution ι) (i : ι) : ℝ :=
  idealChemicalPotential S.muStar S.R S.T S.x i

/-- 【中文】理想溶液的化学势组成律 `μ_i = μ_i^* + R T ln x_i`。
    [English] The ideal-solution chemical-potential law `μ_i = μ_i^* + R T ln x_i`. -/
theorem mu_eq (S : IdealSolution ι) (i : ι) :
    S.mu i = S.muStar i + S.R * S.T * Real.log (S.x i) := rfl

/-- 【中文】`μ_i` 对 `x_i` 的显式表达（展开 `mu` 与 `idealChemicalPotential`）。
    [English] Explicit form of `μ_i` in terms of `x_i` (unfolding `mu` and
    `idealChemicalPotential`). -/
theorem mu_eq_explicit (S : IdealSolution ι) (i : ι) :
    S.mu i = S.muStar i + S.R * S.T * Real.log (S.x i) := by
  simp [mu, idealChemicalPotential]

/-- 【中文】把化学势律写成不依赖结构的显式形式（解包定理）。
    [English] The chemical-potential law in explicit, structure-free form (unpacking
    theorem). -/
theorem chemicalPotential_log_law {ι' : Type*} (muStar : ι' → ℝ) (R T : ℝ) (x : ι' → ℝ)
    (i : ι') :
    idealChemicalPotential muStar R T x i = muStar i + R * T * Real.log (x i) := rfl

end IdealSolution

/-- 【中文】理想蒸气：分压 `p_i`、纯组元蒸气压 `p_i^*` 与化学势
`ν_i = ν_i^* + R T ln (p_i / p_i^*)`。
    [English] An ideal vapor: partial pressures `p_i`, pure-component vapor pressures
`p_i^*`, and chemical potentials `ν_i = ν_i^* + R T ln (p_i / p_i^*)`. -/
structure IdealVapor (ι : Type*) [Fintype ι] where
  /-- 【中文】气体常数 `R`。 [English] Gas constant `R`. -/
  R : ℝ
  /-- 【中文】温度 `T`。 [English] Temperature `T`. -/
  T : ℝ
  /-- 【中文】总压 `p`。 [English] Total pressure `p`. -/
  p : ℝ
  /-- 【中文】各组元分压 `p_i`。 [English] Partial pressures `p_i`. -/
  partialPressure : ι → ℝ
  /-- 【中文】纯组元蒸气压 `p_i^*`。 [English] Pure-component vapor pressures `p_i^*`. -/
  vaporPressure : ι → ℝ
  /-- 【中文】纯蒸气化学势 `ν_i^*`（在 `p_i^*` 处）。 [English] Pure-vapor chemical potentials `ν_i^*` (at `p_i^*`). -/
  nuStar : ι → ℝ
  /-- 【中文】蒸气中组元化学势 `ν_i`。 [English] Chemical potentials `ν_i` in the vapor. -/
  nu : ι → ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  p_pos : 0 < p
  partialPressure_pos : ∀ i, 0 < partialPressure i
  vaporPressure_pos : ∀ i, 0 < vaporPressure i
  nu_eq : ∀ i, nu i = nuStar i + R * T * Real.log (partialPressure i / vaporPressure i)
  convention : QuantityConvention := vaporConvention

namespace IdealVapor

variable {ι : Type*} [Fintype ι]

/-- 【中文】理想蒸气的化学势组成律（结构字段的投影）。
    [English] The ideal-vapor chemical-potential law (projection of the structure field). -/
theorem nu_eq_law (V : IdealVapor ι) (i : ι) :
    V.nu i = V.nuStar i + V.R * V.T * Real.log (V.partialPressure i / V.vaporPressure i) :=
  V.nu_eq i

end IdealVapor

/-- 【中文】由纯组元混合形成溶液的热力学数据。
    [English] Thermodynamic data for mixing pure components into a solution. -/
structure Mixture (ι : Type*) [Fintype ι] where
  /-- 【中文】气体常数 `R`。 [English] Gas constant `R`. -/
  R : ℝ
  /-- 【中文】温度 `T`。 [English] Temperature `T`. -/
  T : ℝ
  /-- 【中文】总压 `p`。 [English] Total pressure `p`. -/
  p : ℝ
  /-- 【中文】各组元初始物质的量 `n_i`。 [English] Initial amounts `n_i` of the components. -/
  n : ι → ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  p_pos : 0 < p
  n_nonneg : ∀ i, 0 ≤ n i
  n_total_pos : 0 < ∑ i, n i
  convention : QuantityConvention := mixtureConvention

namespace Mixture

variable {ι : Type*} [Fintype ι]

/-- 【中文】总物质的量 `∑ n_i`。 [English] Total amount `∑ n_i`. -/
noncomputable def nTotal (M : Mixture ι) : ℝ := ∑ i, M.n i

/-- 【中文】总物质的量为正。 [English] The total amount is positive. -/
theorem nTotal_pos (M : Mixture ι) : 0 < M.nTotal := M.n_total_pos

/-- 【中文】摩尔分数 `x_i = n_i / ∑ n_j`。 [English] Mole fraction `x_i = n_i / ∑ n_j`. -/
noncomputable def moleFraction (M : Mixture ι) (i : ι) : ℝ :=
  M.n i / M.nTotal

/-- 【中文】摩尔分数非负。 [English] Mole fractions are nonnegative. -/
theorem moleFraction_nonneg (M : Mixture ι) (i : ι) : 0 ≤ M.moleFraction i :=
  div_nonneg (M.n_nonneg i) (le_of_lt M.nTotal_pos)

/-- 【中文】摩尔分数之和为 1。 [English] Mole fractions sum to 1. -/
theorem moleFraction_sum (M : Mixture ι) : ∑ i, M.moleFraction i = 1 := by
  unfold moleFraction nTotal
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt M.n_total_pos)

/-- 【中文】`n_i = x_i ∑ n_j`。 [English] `n_i = x_i ∑ n_j`. -/
theorem n_eq_moleFraction_mul_nTotal (M : Mixture ι) (i : ι) :
    M.n i = M.moleFraction i * M.nTotal := by
  unfold moleFraction
  have hne : M.nTotal ≠ 0 := ne_of_gt M.nTotal_pos
  field_simp

/-- 【中文】理想溶液的混合焓 `Δ_mix H = 0`。
    [English] Enthalpy of mixing of an ideal solution, `Δ_mix H = 0`. -/
noncomputable def mixingEnthalpy (_M : Mixture ι) : ℝ := 0

/-- 【中文】混合熵 `Δ_mix S = -R ∑ n_i ln x_i`。
    [English] Entropy of mixing `Δ_mix S = -R ∑ n_i ln x_i`. -/
noncomputable def mixingEntropy (M : Mixture ι) : ℝ :=
  -M.R * ∑ i, M.n i * Real.log (M.moleFraction i)

/-- 【中文】混合 Gibbs 自由能 `Δ_mix G = R T ∑ n_i ln x_i`。
    [English] Gibbs energy of mixing `Δ_mix G = R T ∑ n_i ln x_i`. -/
noncomputable def mixingGibbs (M : Mixture ι) : ℝ :=
  M.R * M.T * ∑ i, M.n i * Real.log (M.moleFraction i)

/-- 【中文】`Δ_mix H = 0`（定义展开）。 [English] `Δ_mix H = 0` (definitional unfolding). -/
theorem mixingEnthalpy_eq_zero (M : Mixture ι) : M.mixingEnthalpy = 0 := rfl

/-- 【中文】`Δ_mix S = -R ∑ n_i ln x_i`（定义展开）。
    [English] `Δ_mix S = -R ∑ n_i ln x_i` (definitional unfolding). -/
theorem mixingEntropy_eq (M : Mixture ι) :
    M.mixingEntropy = -M.R * ∑ i, M.n i * Real.log (M.moleFraction i) := rfl

/-- 【中文】`Δ_mix G = R T ∑ n_i ln x_i`（定义展开）。
    [English] `Δ_mix G = R T ∑ n_i ln x_i` (definitional unfolding). -/
theorem mixingGibbs_eq (M : Mixture ι) :
    M.mixingGibbs = M.R * M.T * ∑ i, M.n i * Real.log (M.moleFraction i) := rfl

/-- 【中文】`Δ_mix G = Δ_mix H - T Δ_mix S`：由 `Δ_mix H = 0` 与两个混合量的定义得到。
    [English] `Δ_mix G = Δ_mix H - T Δ_mix S`, obtained from `Δ_mix H = 0` and the
    definitions of the two mixing quantities. -/
theorem mixingGibbs_eq_enthalpy_sub_T_entropy (M : Mixture ι) :
    M.mixingGibbs = M.mixingEnthalpy - M.T * M.mixingEntropy := by
  unfold mixingGibbs mixingEnthalpy mixingEntropy
  ring

/-- 【中文】若 `n_i = 0`，则该项 `n_i ln x_i = 0`，即卡片约定的 `0 ln 0 = 0`。
    [English] If `n_i = 0` then the term `n_i ln x_i = 0`, i.e. the card's
    `0 ln 0 = 0` convention. -/
theorem zero_amount_term (M : Mixture ι) (i : ι) (h : M.n i = 0) :
    M.n i * Real.log (M.moleFraction i) = 0 := by
  simp [h]

/-- 【中文】由 `Mixture` 的组成得到相应的理想溶液接口（同一组摩尔分数）。
    [English] The ideal-solution interface induced by a `Mixture` (with the same mole
    fractions). -/
noncomputable def toIdealSolution (M : Mixture ι) (muStar : ι → ℝ) : IdealSolution ι where
  R := M.R
  T := M.T
  p := M.p
  x := M.moleFraction
  muStar := muStar
  R_pos := M.R_pos
  T_pos := M.T_pos
  p_pos := M.p_pos
  x_nonneg := M.moleFraction_nonneg
  x_sum := M.moleFraction_sum
  convention := M.convention

/-- 【中文】`toIdealSolution` 保持化学势律（解包/实例化定理）。
    [English] `toIdealSolution` preserves the chemical-potential law (unpacking /
    instantiation theorem). -/
theorem toIdealSolution_mu_eq (M : Mixture ι) (muStar : ι → ℝ) (i : ι) :
    (M.toIdealSolution muStar).mu i
      = muStar i + M.R * M.T * Real.log (M.moleFraction i) := rfl

end Mixture

end Raoult
