/-
  Kelvin Curvature Equation for Equilibrium Vapor Pressure — definitions.

  【中文】本文件固定 Kelvin 方程的宏观毛细模型：纯不可压缩液体、理想蒸气、
  球冠（或一般有符号曲率）液-气界面。核心对象是 `KelvinModel`，它打包了
  温度 `T`、表面张力 `gamma`、液体摩尔体积 `Vm`、平面饱和蒸气压 `pInf`
  以及平面参考态下的化学势 `mu0`；化学势函数 `chemicalPotentialLiquid` 与
  `chemicalPotentialVapor` 分别实现不可压缩液体（对压力线性）与理想蒸气
  （对 `log p` 线性）的本构形式，`DropletEquilibrium` 表示液滴的等温
  化学势相等条件。

  【English】This file fixes the macroscopic capillarity model behind the Kelvin
  equation: a pure incompressible liquid in equilibrium with its ideal vapor
  across a spherical (or generally signed-curvature) liquid–vapor interface.
  The central object is `KelvinModel`, bundling the temperature `T`, surface
  tension `gamma`, liquid molar volume `Vm`, planar saturation pressure `pInf`,
  and the chemical potential `mu0` at the planar reference state. The chemical
  potentials `chemicalPotentialLiquid` and `chemicalPotentialVapor` implement
  the incompressible-liquid (linear in pressure) and ideal-vapor (linear in
  `log p`) constitutive forms, and `DropletEquilibrium` is the isothermal
  equality of chemical potentials for a droplet.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Kelvin

open ChemLean.Kernel

noncomputable section

/-- 【中文】纯液体液滴与其理想蒸气平衡的热力学数据。

字段含义：`constants` 为物理常量接口（含气体常量 `R > 0`）；`T` 为温度（K），
`T_pos : 0 < T`；`gamma` 为液-气表面张力（N/m），`gamma_pos : 0 < gamma`；
`Vm` 为液体摩尔体积（m³/mol），`Vm_pos : 0 < Vm`；`pInf` 为平面界面上的
饱和蒸气压（Pa），`pInf_pos : 0 < pInf`；`mu0` 为平面参考态（压力 `pInf`）
下液相与气相的公共化学势（J/mol）。

[English] Thermodynamic data for a pure liquid droplet in equilibrium with its
ideal vapor.

Fields: `constants` is the physical-constants interface (with gas constant
`R > 0`); `T` is the temperature (K) with `T_pos : 0 < T`; `gamma` is the
liquid–vapor surface tension (N/m) with `gamma_pos : 0 < gamma`; `Vm` is the
liquid molar volume (m³/mol) with `Vm_pos : 0 < Vm`; `pInf` is the saturation
vapor pressure over a planar interface (Pa) with `pInf_pos : 0 < pInf`; `mu0`
is the common chemical potential (J/mol) of the two phases at the planar
reference state of pressure `pInf`. -/
structure KelvinModel where
  constants : PhysicalConstants
  T : ℝ
  T_pos : 0 < T
  gamma : ℝ
  gamma_pos : 0 < gamma
  Vm : ℝ
  Vm_pos : 0 < Vm
  pInf : ℝ
  pInf_pos : 0 < pInf
  mu0 : ℝ
  convention : QuantityConvention := {
    symbol := "γ, Vm, p∞, T"
    unit := "N/m, m^3/mol, Pa, K"
    reference := "planar liquid–vapor interface at temperature T"
  }

namespace KelvinModel

/-- 【中文】气体常量与温度之积为正：`R T > 0`。
[English] The product of the gas constant and temperature is positive: `R T > 0`. -/
theorem RT_pos (M : KelvinModel) : 0 < M.constants.R * M.T :=
  mul_pos M.constants.R_pos M.T_pos

/-- 【中文】`R T ≠ 0`。
[English] `R T ≠ 0`. -/
theorem RT_ne_zero (M : KelvinModel) : M.constants.R * M.T ≠ 0 :=
  ne_of_gt M.RT_pos

/-- 【中文】**解包定理**：模型显式携带的正性假设可以被逐条导出，主定理因此
不是无条件断言，而是在这些卡片给定假设下的条件结论。
[English] **Unwrapping theorem**: the positivity assumptions carried explicitly
by the model can be projected one by one, so the main theorem is a conditional
result under these card-given assumptions rather than an unconditional claim. -/
theorem assumptions_hold (M : KelvinModel) :
    0 < M.T ∧ 0 < M.gamma ∧ 0 < M.Vm ∧ 0 < M.pInf ∧ 0 < M.constants.R :=
  ⟨M.T_pos, M.gamma_pos, M.Vm_pos, M.pInf_pos, M.constants.R_pos⟩

end KelvinModel

/-- 【中文】Laplace 压力 `Δp = 2γ/r`（Pa），即凸液滴内部相对外压的压力升高。
[English] Laplace pressure `Δp = 2γ/r` (Pa), the pressure excess inside a
convex droplet relative to the surrounding vapor. -/
def laplacePressure (M : KelvinModel) (r : ℝ) : ℝ :=
  2 * M.gamma / r

/-- 【中文】液滴内部液相压力 `p_l = p∞ + 2γ/r`（Pa）。
[English] Liquid pressure inside a droplet, `p_l = p∞ + 2γ/r` (Pa). -/
def dropletLiquidPressure (M : KelvinModel) (r : ℝ) : ℝ :=
  M.pInf + laplacePressure M r

/-- 【中文】不可压缩液体的化学势 `μ_l(P) = μ0 + Vm (P - p∞)`（J/mol）：
以平面参考态 `P = p∞` 为基准，对压力线性。
[English] Chemical potential of the incompressible liquid,
`μ_l(P) = μ0 + Vm (P - p∞)` (J/mol): linear in pressure, referenced at the
planar state `P = p∞`. -/
def chemicalPotentialLiquid (M : KelvinModel) (P : ℝ) : ℝ :=
  M.mu0 + M.Vm * (P - M.pInf)

/-- 【中文】理想蒸气的化学势 `μ_v(p) = μ0 + R T log(p/p∞)`（J/mol）：
与平面参考态 `p = p∞` 处的液相共存，压力依赖为对数。
[English] Chemical potential of the ideal vapor,
`μ_v(p) = μ0 + R T log(p/p∞)` (J/mol): coexisting with the liquid at the
planar reference state `p = p∞`, with logarithmic pressure dependence. -/
def chemicalPotentialVapor (M : KelvinModel) (p : ℝ) : ℝ :=
  M.mu0 + M.constants.R * M.T * Real.log (p / M.pInf)

/-- 【中文】半径为 `r` 的液滴在蒸气压 `p` 下的等温平衡条件：
液相（压力 `p∞ + 2γ/r`）与气相的化学势相等。
[English] Isothermal equilibrium condition for a droplet of radius `r` at
vapor pressure `p`: equality of the chemical potentials of the liquid (at
pressure `p∞ + 2γ/r`) and the vapor. -/
def DropletEquilibrium (M : KelvinModel) (r p : ℝ) : Prop :=
  chemicalPotentialVapor M p = chemicalPotentialLiquid M (dropletLiquidPressure M r)

/-- 【中文】Kelvin 指数 `2γVm/(r R T)`（无量纲），即 `log(p_r/p∞)` 的预测值。
[English] Kelvin exponent `2γVm/(r R T)` (dimensionless), the predicted value
of `log(p_r/p∞)`. -/
def kelvinExponent (M : KelvinModel) (r : ℝ) : ℝ :=
  2 * M.gamma * M.Vm / (r * M.constants.R * M.T)

/-- 【中文】Kelvin 预测的液滴平衡蒸气压 `p_r = p∞ exp(2γVm/(r R T))`（Pa）。
[English] Kelvin-predicted equilibrium vapor pressure of the droplet,
`p_r = p∞ exp(2γVm/(r R T))` (Pa). -/
def kelvinPressure (M : KelvinModel) (r : ℝ) : ℝ :=
  M.pInf * Real.exp (kelvinExponent M r)

/-- 【中文】有符号曲率下的 Kelvin 指数 `γVmκ/(R T)`（无量纲）；对球滴
`κ = 2/r`，凹液面 `κ < 0`。
[English] Kelvin exponent at signed curvature, `γVmκ/(R T)` (dimensionless);
`κ = 2/r` for a spherical droplet and `κ < 0` for a concave liquid surface. -/
def kelvinExponentKappa (M : KelvinModel) (kappa : ℝ) : ℝ :=
  M.gamma * M.Vm * kappa / (M.constants.R * M.T)

/-- 【中文】有符号曲率下的 Kelvin 蒸气压 `p(κ) = p∞ exp(γVmκ/(R T))`（Pa）。
[English] Kelvin vapor pressure at signed curvature,
`p(κ) = p∞ exp(γVmκ/(R T))` (Pa). -/
def kelvinPressureKappa (M : KelvinModel) (kappa : ℝ) : ℝ :=
  M.pInf * Real.exp (kelvinExponentKappa M kappa)

/-- 【中文】有符号曲率 `κ` 下的等温平衡条件：液相压力为 `p∞ + γκ`（Laplace
压力的曲率形式），其化学势等于蒸气压 `p` 下的气相化学势。
[English] Isothermal equilibrium condition at signed curvature `κ`: the liquid
pressure is `p∞ + γκ` (curvature form of the Laplace pressure), and its
chemical potential equals that of the vapor at pressure `p`. -/
def SignedCurvatureEquilibrium (M : KelvinModel) (kappa p : ℝ) : Prop :=
  chemicalPotentialVapor M p = chemicalPotentialLiquid M (M.pInf + M.gamma * kappa)

end

end Kelvin
