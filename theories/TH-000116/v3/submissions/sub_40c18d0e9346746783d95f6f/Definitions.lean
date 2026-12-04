import ChemLean.Kernel.Units
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  Definitions module / 定义模块.

  【中文】本模块给出理论卡涉及的对象与关系：
  * `logK` — 无量纲标准平衡常数的自然对数 $\ln K^\circ(T)$；
  * `vantHoffRHS` — van't Hoff 方程右端 $\Delta_rH^\circ(T)/(RT^2)$；
  * `VanHoffModel` — 标准态反应平衡温度模型：物理常数 `PhysicalConstants`（提供 $R>0$）、
    固定标准态约定 `ReferenceState`、$K^\circ$、$\Delta_rH^\circ$，以及微分形式
    $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$；
  * `VanHoffModel.IsEndothermic` / `VanHoffModel.IsExothermic` — 吸热 / 放热符号条件；
  * `VanHoffModel.ConstantEnthalpyOn` — $\Delta_rH^\circ$ 在 $[T_1,T_2]$ 内恒等于常数 $h$；
  * `VanHoffModel.TwoTemperatureRelation` — 积分形式
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(\Delta_rH^\circ/R)(1/T_2-1/T_1)$；
  * `VanHoffModel.ConstantEnthalpyIntegrated` — 恒焓积分式对所有正温度对精确成立；
  * `VanHoffModel.KirchhoffBridge` — 热容变化显著时 $\Delta_rH^\circ$ 随温度变化的显式桥前提
    $d\Delta_rH^\circ/dT=\Delta_rC_p^\circ(T)$；
  * `vantHoffRhsDimension` — van't Hoff 方程右端的 SI 量纲检验。

  [English] This module introduces the objects and relations of the Theory Card:
  * `logK` — the natural logarithm $\ln K^\circ(T)$ of the dimensionless standard equilibrium constant;
  * `vantHoffRHS` — the right-hand side $\Delta_rH^\circ(T)/(RT^2)$ of the van't Hoff equation;
  * `VanHoffModel` — the standard-state reaction-equilibrium temperature model: physical constants
    `PhysicalConstants` (supplying $R>0$), the fixed standard-state convention `ReferenceState`,
    $K^\circ$, $\Delta_rH^\circ$, and the differential form
    $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$;
  * `VanHoffModel.IsEndothermic` / `VanHoffModel.IsExothermic` — the endothermic / exothermic sign
    conditions;
  * `VanHoffModel.ConstantEnthalpyOn` — $\Delta_rH^\circ$ equals the constant $h$ throughout
    $[T_1,T_2]$;
  * `VanHoffModel.TwoTemperatureRelation` — the integrated form
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(\Delta_rH^\circ/R)(1/T_2-1/T_1)$;
  * `VanHoffModel.ConstantEnthalpyIntegrated` — the constant-enthalpy integrated form holds exactly
    for every pair of positive temperatures;
  * `VanHoffModel.KirchhoffBridge` — the explicit bridge premise
    $d\Delta_rH^\circ/dT=\Delta_rC_p^\circ(T)$ by which significant heat-capacity changes make
    $\Delta_rH^\circ$ temperature dependent;
  * `vantHoffRhsDimension` — the SI dimension check for the right-hand side of the van't Hoff equation.

  Kernel reuse / kernel 复用：`PhysicalConstants`、`ReferenceState`、`HeatCapacityCurve`、
  `EquilibriumInterface`、`Dimension` 均来自 `ChemLean.Kernel.Units` 与 `ChemLean.Kernel.Thermo`，
  本工件不重写这些概念。分析性陈述直接作用在 `ℝ` 上（与 kernel `Quantity` 的 `.val` 投影一致），
  单位与参考态约定记录在 manifest 的 `units_conventions` 中。
-/

namespace VANTHOFF

open ChemLean.Kernel

/-- `ln K°(T)`: the natural logarithm of the dimensionless standard equilibrium constant
    as a function of temperature. / 无量纲标准平衡常数的自然对数 $\ln K^\circ(T)$。 -/
noncomputable def logK (K : ℝ → ℝ) : ℝ → ℝ := fun T => Real.log (K T)

/-- Right-hand side of the van't Hoff equation, `ΔrH°(T) / (R T²)`.
    / van't Hoff 方程右端 $\Delta_rH^\circ(T)/(RT^2)$。 -/
noncomputable def vantHoffRHS (R : ℝ) (ΔH : ℝ → ℝ) (T : ℝ) : ℝ := ΔH T / (R * T ^ 2)

/-- Standard-state reaction-equilibrium temperature model of the Theory Card.
    / 理论卡的标准态反应平衡温度模型。

    * `constants` — physical constants, supplying the molar gas constant `R > 0`;
    * `stdState` — the standard-state convention, fixed once and for all (independent of `T`);
    * `K` — the dimensionless standard equilibrium constant $K^\circ(T)$;
    * `ΔH` — the standard reaction enthalpy $\Delta_rH^\circ(T)$;
    * `K_pos` — $K^\circ(T)>0$ on the positive temperature axis;
    * `vantHoff` — the van't Hoff differential form
      $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$ for $T>0$. -/
structure VanHoffModel where
  constants : PhysicalConstants
  stdState : ReferenceState
  K : ℝ → ℝ
  ΔH : ℝ → ℝ
  K_pos : ∀ T, 0 < T → 0 < K T
  vantHoff : ∀ T, 0 < T → HasDerivAt (logK K) (vantHoffRHS constants.R ΔH T) T

namespace VanHoffModel

/-- The molar gas constant `R` of the model. / 模型的摩尔气体常数 $R$。 -/
def R (M : VanHoffModel) : ℝ := M.constants.R

theorem R_pos (M : VanHoffModel) : 0 < M.R := M.constants.R_pos

theorem R_ne_zero (M : VanHoffModel) : M.R ≠ 0 := M.constants.R_ne_zero

/-- Endothermic on the positive temperature axis: `ΔrH°(T) > 0` for every `T > 0`.
    / 吸热反应：在正温度轴上处处 $\Delta_rH^\circ(T)>0$。 -/
def IsEndothermic (M : VanHoffModel) : Prop := ∀ T, 0 < T → 0 < M.ΔH T

/-- Exothermic on the positive temperature axis: `ΔrH°(T) < 0` for every `T > 0`.
    / 放热反应：在正温度轴上处处 $\Delta_rH^\circ(T)<0$。 -/
def IsExothermic (M : VanHoffModel) : Prop := ∀ T, 0 < T → M.ΔH T < 0

/-- `ΔrH°` is independent of `T` on `[T₁, T₂]` and equal to the constant `h`.
    / $\Delta_rH^\circ$ 在 $[T_1,T_2]$ 内不依赖 $T$，恒等于常数 $h$。 -/
def ConstantEnthalpyOn (M : VanHoffModel) (h T₁ T₂ : ℝ) : Prop :=
  ∀ T, T₁ ≤ T → T ≤ T₂ → M.ΔH T = h

/-- The integrated (two-temperature) van't Hoff relation with constant enthalpy `h`:
    `ln[K°(T₂)/K°(T₁)] = -(h/R)(1/T₂ - 1/T₁)`.
    / 恒焓积分形式（两温度关系）
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$。 -/
def TwoTemperatureRelation (M : VanHoffModel) (h T₁ T₂ : ℝ) : Prop :=
  Real.log (M.K T₂ / M.K T₁) = -(h / M.constants.R) * (1 / T₂ - 1 / T₁)

/-- The constant-enthalpy integrated form holds exactly for every pair of positive temperatures.
    / 恒焓积分式对每一对正温度都精确成立。 -/
def ConstantEnthalpyIntegrated (M : VanHoffModel) (h : ℝ) : Prop :=
  ∀ T₁ T₂, 0 < T₁ → T₁ < T₂ → M.TwoTemperatureRelation h T₁ T₂

/-- `ln K°(T) + (h/R)·T⁻¹`: the quantity whose derivative vanishes when `ΔrH° ≡ h`.
    / 当 $\Delta_rH^\circ\equiv h$ 时导数为零的辅助函数 $\ln K^\circ(T)+(h/R)T^{-1}$。 -/
noncomputable def shiftedLogK (M : VanHoffModel) (h : ℝ) : ℝ → ℝ :=
  fun T => logK M.K T + (h / M.constants.R) * T⁻¹

/-- Derivative of `shiftedLogK M h`, namely `(ΔrH°(T) - h) / (R T²)`.
    / `shiftedLogK M h` 的导数 $(\Delta_rH^\circ(T)-h)/(RT^2)$。 -/
noncomputable def shiftedLogKDeriv (M : VanHoffModel) (h : ℝ) : ℝ → ℝ :=
  fun T => (M.ΔH T - h) / (M.constants.R * T ^ 2)

/-- Kirchhoff-type bridge premise: `dΔrH°/dT = ΔrCp°(T)` on the positive temperature axis.
    The Theory Card states that significant heat-capacity changes make the reaction enthalpy
    temperature dependent, but does not state the mechanism; this bridge is kept as an explicit
    hypothesis.
    / Kirchhoff 型桥前提：正温度轴上 $d\Delta_rH^\circ/dT=\Delta_rC_p^\circ(T)$。理论卡声明热容变化显著时
    反应焓随温度变化，但未给出机制；该桥前提作为显式假设保留。 -/
def KirchhoffBridge (M : VanHoffModel) (Cp : HeatCapacityCurve) : Prop :=
  ∀ T, 0 < T → HasDerivAt M.ΔH (Cp.Cp T) T

/-- Kernel `EquilibriumInterface` instantiated at temperature `T`. This only records that the
    model's `K°(T)` fits the shared kernel equilibrium interface; no claim about `ΔrG°` is made.
    / 在温度 $T$ 处实例化 kernel 的 `EquilibriumInterface`。仅记录模型的 $K^\circ(T)$ 接入共享 kernel
    平衡接口，本工件不对 $\Delta_rG^\circ$ 作任何断言。 -/
noncomputable def equilibriumAt (M : VanHoffModel) (T : ℝ) (hT : 0 < T) : EquilibriumInterface :=
  { constants := M.constants, T := T, T_pos := hT, K := M.K T, K_pos := M.K_pos T hT }

theorem deltaGStd_equilibriumAt (M : VanHoffModel) (T : ℝ) (hT : 0 < T) :
    (M.equilibriumAt T hT).deltaGStd = -(M.constants.R * T * Real.log (M.K T)) := rfl

end VanHoffModel

/-- SI dimension of the right-hand side `ΔrH°/(R T²)` of the van't Hoff equation, computed from
    the kernel dimensions `molarEnergy`, `molarEntropy` and `temperature`.
    / van't Hoff 方程右端 $\Delta_rH^\circ/(RT^2)$ 的 SI 量纲，由 kernel 的 `molarEnergy`、
    `molarEntropy` 与 `temperature` 组合而成。 -/
def vantHoffRhsDimension : Dimension :=
  Dimension.molarEnergy - (Dimension.molarEntropy + Dimension.temperature + Dimension.temperature)

/-- The right-hand side of the van't Hoff equation has dimension `temperature⁻¹`, matching
    `d ln K°/dT` for the dimensionless `K°`.
    / van't Hoff 方程右端的量纲为 $\Theta^{-1}$，与无量纲 $K^\circ$ 的 $d\ln K^\circ/dT$ 一致。 -/
theorem vantHoffRhsDimension_eq : vantHoffRhsDimension = -Dimension.temperature := by
  decide

end VANTHOFF
