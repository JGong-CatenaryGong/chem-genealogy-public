import Proofs

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  Statements module / 陈述模块.

  【中文】本模块把理论卡的陈述打包为命题，并给出主定理：
  * `DifferentialFormStatement` — $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$；
  * `SignShiftStatement` — 吸热时 $K^\circ$ 随 $T$ 增大，放热时随 $T$ 减小；
  * `IntegratedFormStatement` — 恒焓时 $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$；
  * `NonExactnessStatement` — 反应焓随温度变化时恒焓积分式不再精确；
  * `VanHoffStatement` — 上述三部分的合取；
  * `vanthoff_main` — 主定理（`primary_declaration`）；
  * `vantHoff_not_exact` / `vantHoff_not_exact_of_kirchhoff` — 卡片末句的两个版本。

  [English] This module packages the Theory Card statements as propositions and proves the main
  theorems:
  * `DifferentialFormStatement` — $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$;
  * `SignShiftStatement` — endothermic reactions have increasing $K^\circ$, exothermic reactions
    decreasing $K^\circ$;
  * `IntegratedFormStatement` — for constant enthalpy,
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$;
  * `NonExactnessStatement` — when the reaction enthalpy depends on temperature the
    constant-enthalpy integrated form is no longer exact;
  * `VanHoffStatement` — the conjunction of the first three parts;
  * `vanthoff_main` — the main theorem (`primary_declaration`);
  * `vantHoff_not_exact` / `vantHoff_not_exact_of_kirchhoff` — the two versions of the card's
    last sentence.
-/

namespace VANTHOFF

open ChemLean.Kernel

/-- Card statement, part 1: the van't Hoff differential form
    `d ln K°/dT = ΔrH°/(R T²)` for `T > 0`.
    / 卡片陈述第一部分：van't Hoff 微分形式 $d\ln K^\circ/dT=\Delta_rH^\circ/(RT^2)$（$T>0$）。 -/
def DifferentialFormStatement (M : VanHoffModel) : Prop :=
  ∀ T, 0 < T → deriv (logK M.K) T = M.ΔH T / (M.constants.R * T ^ 2)

/-- Card statement, part 2: the sign of `ΔrH°` decides the temperature shift of `K°`.
    / 卡片陈述第二部分：$\Delta_rH^\circ$ 的符号决定 $K^\circ$ 随温度的移动方向。 -/
def SignShiftStatement (M : VanHoffModel) (T₁ T₂ : ℝ) : Prop :=
  (M.IsEndothermic → M.K T₁ < M.K T₂) ∧ (M.IsExothermic → M.K T₂ < M.K T₁)

/-- Card statement, part 3: the integrated two-temperature form for constant enthalpy.
    / 卡片陈述第三部分：恒焓时的两温度积分形式。 -/
def IntegratedFormStatement (M : VanHoffModel) (h T₁ T₂ : ℝ) : Prop :=
  M.ConstantEnthalpyOn h T₁ T₂ → M.TwoTemperatureRelation h T₁ T₂

/-- Card statement, last sentence: the constant-enthalpy integrated form is not exact when
    `ΔrH°` depends on `T`.
    / 卡片末句：反应焓随温度变化时恒焓积分式不再精确。 -/
def NonExactnessStatement (M : VanHoffModel) (h : ℝ) : Prop :=
  (∃ T, 0 < T ∧ M.ΔH T ≠ h) → ¬ M.ConstantEnthalpyIntegrated h

/-- The bundled Theory Card statement for temperatures `0 < T₁ < T₂`: the differential form, the
    sign-controlled temperature shift, and the integrated form under constant enthalpy.
    / 理论卡在 $0<T_1<T_2$ 下的打包陈述：微分形式、符号控制的温度移动，以及恒焓积分形式。 -/
def VanHoffStatement (M : VanHoffModel) (h T₁ T₂ : ℝ) : Prop :=
  DifferentialFormStatement M ∧ SignShiftStatement M T₁ T₂ ∧ M.TwoTemperatureRelation h T₁ T₂

/-- The van't Hoff differential form holds on the positive temperature axis.
    / van't Hoff 微分形式在正温度轴上成立。 -/
theorem vantHoff_differential_form (M : VanHoffModel) : DifferentialFormStatement M :=
  fun T hT => M.logK_deriv T hT

/-- The sign of `ΔrH°` decides whether `K°` increases or decreases between `T₁` and `T₂`.
    / $\Delta_rH^\circ$ 的符号决定 $K^\circ$ 在 $T_1$、$T_2$ 之间增大还是减小。 -/
theorem vantHoff_sign_shift (M : VanHoffModel) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hlt : T₁ < T₂) : SignShiftStatement M T₁ T₂ :=
  ⟨fun hendo => M.K_lt_of_endothermic hendo hT₁ hT₂ hlt,
    fun hexo => M.K_gt_of_exothermic hexo hT₁ hT₂ hlt⟩

/-- Constant enthalpy on `[T₁, T₂]` implies the integrated two-temperature relation.
    / 在 $[T_1,T_2]$ 上恒焓蕴含两温度积分关系。 -/
theorem vantHoff_integrated_form (M : VanHoffModel) (h T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hle : T₁ ≤ T₂) : IntegratedFormStatement M h T₁ T₂ :=
  fun hconst => M.twoTemperatureRelation_of_constant_enthalpy h T₁ T₂ hT₁ hT₂ hle hconst

/-- Main theorem of the artifact (`primary_declaration`): for a van't Hoff model and temperatures
    `0 < T₁ < T₂` with `ΔrH° ≡ h` on `[T₁, T₂]`, the differential form holds, an endothermic
    reaction has increasing `K°`, an exothermic reaction decreasing `K°`, and
    `ln[K°(T₂)/K°(T₁)] = -(h/R)(1/T₂ - 1/T₁)`.
    / 本工件主定理（`primary_declaration`）：对 van't Hoff 模型与 $0<T_1<T_2$，若
    $\Delta_rH^\circ\equiv h$ 于 $[T_1,T_2]$，则微分形式成立，吸热反应 $K^\circ$ 随 $T$ 增大，
    放热反应 $K^\circ$ 随 $T$ 减小，且
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$。 -/
theorem vanthoff_main (M : VanHoffModel) (h T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hlt : T₁ < T₂) (hconst : M.ConstantEnthalpyOn h T₁ T₂) :
    VanHoffStatement M h T₁ T₂ :=
  ⟨vantHoff_differential_form M, vantHoff_sign_shift M hT₁ hT₂ hlt,
    vantHoff_integrated_form M h T₁ T₂ hT₁ hT₂ (le_of_lt hlt) hconst⟩

/-- The card's last sentence: when `ΔrH°` depends on `T`, the constant-enthalpy integrated form
    is not exact.
    / 卡片末句：当 $\Delta_rH^\circ$ 随 $T$ 变化时，恒焓积分式不再精确。 -/
theorem vantHoff_not_exact (M : VanHoffModel) (h : ℝ) : NonExactnessStatement M h :=
  fun hdep => M.not_exact_of_temperature_dependent_enthalpy h hdep

/-- Heat-capacity version of the card's last sentence: under the explicit Kirchhoff-type bridge,
    `ΔrCp°(T₀) ≠ 0` makes the constant-enthalpy integrated form inexact.
    / 卡片末句的热容版本：在显式 Kirchhoff 型桥前提下，$\Delta_rC_p^\circ(T_0)\ne0$ 使恒焓积分式不精确。 -/
theorem vantHoff_not_exact_of_kirchhoff (M : VanHoffModel) (Cp : HeatCapacityCurve)
    (hK : M.KirchhoffBridge Cp) (T₀ : ℝ) (hT₀ : 0 < T₀) (hCp : Cp.Cp T₀ ≠ 0) :
    ¬ M.ConstantEnthalpyIntegrated (M.ΔH T₀) :=
  M.not_exact_of_kirchhoff Cp hK T₀ hT₀ hCp

end VANTHOFF
