import Proofs.Integration

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  `Proofs.Checks` — concrete models, non-vacuity and nontriviality checks.
  / 具体模型、非空性与非平凡性检验。

  【中文】本模块构造两个满足 van't Hoff 微分形式的显式模型，并据此检验形式化不是空洞的：
  * `constantEnthalpyModel` — 恒焓模型 $K^\circ(T)=\exp[-(h/R)/T]$、$\Delta_rH^\circ\equiv h$；
    它是吸热模型（$h>0$）的具体实例，积分式在其上精确成立；
  * `heatCapacityModel` — 变焓模型 $\Delta_rH^\circ(T)=h+cT$、
    $K^\circ(T)=\exp[-(h/R)/T+(c/R)\ln T]$，即恒定 $\Delta_rC_p^\circ=c$ 的 Kirchhoff 情形；
    $c\ne0$ 时恒焓积分式不精确；
  * `unitConstants` / `illustrativeStandardState` — 仅用于非空性检验的最小实例；
  * `vantHoffRhsDimension_eq` 的量纲检验已在 `Definitions` 中给出。
  这些数值实例只用于检验形式化的非空性，不是真实化学体系的平衡常数。

  [English] This module builds two explicit models satisfying the van't Hoff differential form and
  uses them to check that the formalization is not vacuous:
  * `constantEnthalpyModel` — the constant-enthalpy model $K^\circ(T)=\exp[-(h/R)/T]$ with
    $\Delta_rH^\circ\equiv h$; it is a concrete endothermic instance ($h>0$) on which the integrated
    form holds exactly;
  * `heatCapacityModel` — the variable-enthalpy model $\Delta_rH^\circ(T)=h+cT$ with
    $K^\circ(T)=\exp[-(h/R)/T+(c/R)\ln T]$, i.e. the Kirchhoff case of constant
    $\Delta_rC_p^\circ=c$; for $c\ne0$ the constant-enthalpy integrated form is inexact;
  * `unitConstants` / `illustrativeStandardState` — minimal instances used only for the
    non-vacuity checks;
  * the dimension check `vantHoffRhsDimension_eq` is already given in `Definitions`.
  These numerical instances only witness non-vacuity of the formalization; they are not equilibrium
  constants of a real chemical system.
-/

namespace VANTHOFF

open ChemLean.Kernel

/-- Minimal `PhysicalConstants` instance with all constants equal to `1`, used only for the
    non-vacuity checks. / 仅用于非空性检验的最小 `PhysicalConstants` 实例（所有常数取 1）。 -/
def unitConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Illustrative fixed standard state (298.15 K, 1 bar) used only for the non-vacuity checks; the
    results of this artifact are parametric in `VanHoffModel.stdState`.
    / 仅用于非空性检验的示例固定标准态（298.15 K、1 bar）；本工件的结论对
    `VanHoffModel.stdState` 是参数化的。 -/
def illustrativeStandardState : ReferenceState where
  temperature := 298.15
  pressure := 100000
  temperature_pos := by norm_num
  pressure_pos := by norm_num

/-- Constant-enthalpy van't Hoff model: `K°(T) = exp(-(h/R)/T)` and `ΔrH° ≡ h`.
    / 恒焓 van't Hoff 模型：$K^\circ(T)=\exp[-(h/R)/T]$，$\Delta_rH^\circ\equiv h$。 -/
noncomputable def constantEnthalpyModel (C : PhysicalConstants) (ref : ReferenceState) (h : ℝ) :
    VanHoffModel :=
  let K : ℝ → ℝ := fun T => Real.exp (-(h / C.R) * T⁻¹)
  { constants := C
    stdState := ref
    K := K
    ΔH := fun _ => h
    K_pos := fun _ _ => Real.exp_pos _
    vantHoff := by
      intro T hT
      have hlogK : logK K = fun T => -(h / C.R) * T⁻¹ := by
        ext x
        show Real.log (Real.exp (-(h / C.R) * x⁻¹)) = -(h / C.R) * x⁻¹
        exact Real.log_exp _
      rw [hlogK]
      have hd : HasDerivAt (fun y : ℝ => -(h / C.R) * y⁻¹) (-(h / C.R) * (-(T ^ 2)⁻¹)) T :=
        (hasDerivAt_inv hT.ne').const_mul (-(h / C.R))
      refine hd.congr_deriv ?_
      unfold vantHoffRHS
      have hR : C.R ≠ 0 := C.R_ne_zero
      have hT0 : T ≠ 0 := hT.ne'
      field_simp }

/-- Variable-enthalpy van't Hoff model (Kirchhoff case with constant `ΔrCp° = c`):
    `ΔrH°(T) = h + c·T` and `K°(T) = exp(-(h/R)/T + (c/R)·ln T)`.
    / 变焓 van't Hoff 模型（恒定 $\Delta_rC_p^\circ=c$ 的 Kirchhoff 情形）：
    $\Delta_rH^\circ(T)=h+cT$，$K^\circ(T)=\exp[-(h/R)/T+(c/R)\ln T]$。 -/
noncomputable def heatCapacityModel (C : PhysicalConstants) (ref : ReferenceState) (h c : ℝ) :
    VanHoffModel :=
  let K : ℝ → ℝ := fun T => Real.exp (-(h / C.R) * T⁻¹ + (c / C.R) * Real.log T)
  { constants := C
    stdState := ref
    K := K
    ΔH := fun T => h + c * T
    K_pos := fun _ _ => Real.exp_pos _
    vantHoff := by
      intro T hT
      have hlogK : logK K = fun T => -(h / C.R) * T⁻¹ + (c / C.R) * Real.log T := by
        ext x
        show Real.log (Real.exp (-(h / C.R) * x⁻¹ + (c / C.R) * Real.log x)) =
          -(h / C.R) * x⁻¹ + (c / C.R) * Real.log x
        exact Real.log_exp _
      rw [hlogK]
      have hd1 : HasDerivAt (fun y : ℝ => -(h / C.R) * y⁻¹) (-(h / C.R) * (-(T ^ 2)⁻¹)) T :=
        (hasDerivAt_inv hT.ne').const_mul (-(h / C.R))
      have hd2 : HasDerivAt (fun y : ℝ => (c / C.R) * Real.log y) ((c / C.R) * T⁻¹) T :=
        (Real.hasDerivAt_log hT.ne').const_mul (c / C.R)
      refine (hd1.add hd2).congr_deriv ?_
      unfold vantHoffRHS
      have hR : C.R ≠ 0 := C.R_ne_zero
      have hT0 : T ≠ 0 := hT.ne'
      field_simp }

/-- `constantEnthalpyModel` with `h > 0` is endothermic.
    / $h>0$ 时 `constantEnthalpyModel` 为吸热模型。 -/
theorem constantEnthalpyModel_isEndothermic (C : PhysicalConstants) (ref : ReferenceState)
    {h : ℝ} (hh : 0 < h) : (constantEnthalpyModel C ref h).IsEndothermic :=
  fun _ _ => hh

/-- On `constantEnthalpyModel` with `h > 0`, `K°` increases with `T`: the sign statement of the
    card instantiated on a concrete model.
    / 在 $h>0$ 的 `constantEnthalpyModel` 上 $K^\circ$ 随 $T$ 增大：卡片符号结论的具体实例。 -/
theorem constantEnthalpyModel_K_increasing (C : PhysicalConstants) (ref : ReferenceState)
    {h : ℝ} (hh : 0 < h) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlt : T₁ < T₂) :
    (constantEnthalpyModel C ref h).K T₁ < (constantEnthalpyModel C ref h).K T₂ :=
  (constantEnthalpyModel C ref h).K_lt_of_endothermic
    (constantEnthalpyModel_isEndothermic C ref hh) hT₁ hT₂ hlt

/-- On `constantEnthalpyModel` the constant-enthalpy integrated form holds exactly.
    / 在 `constantEnthalpyModel` 上恒焓积分式精确成立。 -/
theorem constantEnthalpyModel_integrated (C : PhysicalConstants) (ref : ReferenceState)
    (h T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) :
    (constantEnthalpyModel C ref h).TwoTemperatureRelation h T₁ T₂ :=
  (constantEnthalpyModel C ref h).twoTemperatureRelation_of_constant_enthalpy h T₁ T₂ hT₁ hT₂ hle
    (fun _ _ _ => rfl)

/-- `heatCapacityModel` satisfies the Kirchhoff-type bridge with constant `ΔrCp° = c`.
    / `heatCapacityModel` 满足恒定 $\Delta_rC_p^\circ=c$ 的 Kirchhoff 型桥前提。 -/
theorem heatCapacityModel_kirchhoff (C : PhysicalConstants) (ref : ReferenceState) (h c : ℝ) :
    (heatCapacityModel C ref h c).KirchhoffBridge { Cp := fun _ => c } := by
  intro T _
  show HasDerivAt (fun T : ℝ => h + c * T) c T
  have hd : HasDerivAt (fun y : ℝ => h + c * y) (0 + c * 1) T :=
    (hasDerivAt_const T h).add ((hasDerivAt_id T).const_mul c)
  exact hd.congr_deriv (by ring)

/-- On `heatCapacityModel` with `c ≠ 0` the constant-enthalpy integrated form is not exact:
    a concrete witness for the card's last sentence.
    / 在 $c\ne0$ 的 `heatCapacityModel` 上恒焓积分式不精确：卡片末句的具体见证。 -/
theorem heatCapacityModel_not_exact (C : PhysicalConstants) (ref : ReferenceState) (h : ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ (heatCapacityModel C ref h c).ConstantEnthalpyIntegrated h := by
  refine (heatCapacityModel C ref h c).not_exact_of_temperature_dependent_enthalpy h
    ⟨1, zero_lt_one, ?_⟩
  show h + c * 1 ≠ h
  intro heq
  apply hc
  linarith

/-- Non-vacuity: the model class is inhabited.
    / 非空性：模型类非空。 -/
theorem vanthoffModel_nonempty : Nonempty VanHoffModel :=
  ⟨constantEnthalpyModel unitConstants illustrativeStandardState 1⟩

/-- Non-vacuity: an endothermic model exists.
    / 非空性：存在吸热模型。 -/
theorem endothermicModel_nonempty : ∃ M : VanHoffModel, M.IsEndothermic :=
  ⟨constantEnthalpyModel unitConstants illustrativeStandardState 1,
    constantEnthalpyModel_isEndothermic unitConstants illustrativeStandardState zero_lt_one⟩

/-- Non-vacuity: a model on which the constant-enthalpy integrated form fails exists.
    / 非空性：存在使恒焓积分式失效的模型。 -/
theorem nonExactModel_nonempty :
    ∃ M : VanHoffModel, ∃ h : ℝ, ¬ M.ConstantEnthalpyIntegrated h :=
  ⟨heatCapacityModel unitConstants illustrativeStandardState 1 1, 1,
    heatCapacityModel_not_exact unitConstants illustrativeStandardState 1 one_ne_zero⟩

/-- Concrete numerical instance of the integrated form: for `R = 1`, `h = 1`, `T₁ = 1`,
    `T₂ = 2` the constant-enthalpy model gives `ln[K°(2)/K°(1)] = 1/2`.
    / 积分形式的具体数值实例：$R=1$、$h=1$、$T_1=1$、$T_2=2$ 时恒焓模型给出
    $\ln[K^\circ(2)/K^\circ(1)]=1/2$。 -/
theorem constantEnthalpyModel_log_ratio_example :
    Real.log ((constantEnthalpyModel unitConstants illustrativeStandardState 1).K 2 /
      (constantEnthalpyModel unitConstants illustrativeStandardState 1).K 1) = 1 / 2 := by
  have hrel := constantEnthalpyModel_integrated unitConstants illustrativeStandardState 1 1 2
    zero_lt_one (by norm_num) (by norm_num)
  unfold VanHoffModel.TwoTemperatureRelation at hrel
  have hrhs : -(1 / unitConstants.R) * (1 / (2 : ℝ) - 1 / (1 : ℝ)) = 1 / 2 := by
    norm_num [unitConstants]
  exact hrel.trans hrhs

end VANTHOFF
