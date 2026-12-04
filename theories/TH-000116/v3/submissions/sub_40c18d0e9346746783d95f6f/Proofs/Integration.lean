import Proofs.Properties

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  `Proofs.Integration` — the integrated two-temperature form, its exactness, and its failure when
  `ΔrH°` depends on `T`.
  / 积分（两温度）形式、其精确性，以及 $\Delta_rH^\circ$ 随温度变化时的失效。

  【中文】本模块证明：
  * `shiftedLogK_eq_of_twoTemperatureRelation` / `twoTemperatureRelation_of_shiftedLogK_eq` —
    两温度关系与「移位对数在两温度处相等」互为充要；
  * `shiftedLogK_eq_of_constant_enthalpy` — 若 $\Delta_rH^\circ$ 在 $[T_1,T_2]$ 上恒等于 $h$，
    则移位对数在该区间两端相等（由 Lagrange 中值定理 `exists_hasDerivAt_eq_slope`）；
  * `twoTemperatureRelation_of_constant_enthalpy` — 恒焓积分式
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$；
  * `enthalpy_const_of_exact_integrated` — 逆方向：若恒焓积分式对所有正温度对精确成立，
    则 $\Delta_rH^\circ(T)\equiv h$（无需连续性假设）；
  * `not_exact_of_temperature_dependent_enthalpy` — 卡片末句：反应焓随温度变化时恒焓积分式不再精确；
  * `enthalpy_dependent_of_kirchhoff` / `not_exact_of_kirchhoff` — 热容变化显著
    （`KirchhoffBridge` 下 $\Delta_rC_p^\circ(T_0)\ne0$）时反应焓非常数，因而恒焓积分式不精确。

  [English] This module proves:
  * `shiftedLogK_eq_of_twoTemperatureRelation` / `twoTemperatureRelation_of_shiftedLogK_eq` — the
    two-temperature relation is equivalent to equality of the shifted logarithm at the two
    temperatures;
  * `shiftedLogK_eq_of_constant_enthalpy` — if $\Delta_rH^\circ$ equals $h$ throughout
    $[T_1,T_2]$, the shifted logarithm agrees at the two endpoints (Lagrange's mean value theorem
    `exists_hasDerivAt_eq_slope`);
  * `twoTemperatureRelation_of_constant_enthalpy` — the constant-enthalpy integrated form
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$;
  * `enthalpy_const_of_exact_integrated` — the converse: if the constant-enthalpy integrated form
    holds exactly for all positive temperature pairs, then $\Delta_rH^\circ(T)\equiv h$
    (no continuity hypothesis is needed);
  * `not_exact_of_temperature_dependent_enthalpy` — the card's last sentence: when the reaction
    enthalpy depends on temperature the constant-enthalpy integrated form is not exact;
  * `enthalpy_dependent_of_kirchhoff` / `not_exact_of_kirchhoff` — significant heat-capacity change
    ($\Delta_rC_p^\circ(T_0)\ne0$ under `KirchhoffBridge`) makes the reaction enthalpy non-constant,
    hence the constant-enthalpy integrated form inexact.
-/

namespace VANTHOFF

open ChemLean.Kernel

namespace VanHoffModel

/-- The two-temperature relation holds iff the shifted logarithm agrees at `T₁` and `T₂`
    (direction `relation → equality`).
    / 两温度关系成立当且仅当移位对数在 $T_1$、$T_2$ 处相等（本引理为「关系 → 相等」方向）。 -/
theorem shiftedLogK_eq_of_twoTemperatureRelation (M : VanHoffModel) (h T₁ T₂ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hrel : M.TwoTemperatureRelation h T₁ T₂) :
    M.shiftedLogK h T₁ = M.shiftedLogK h T₂ := by
  unfold TwoTemperatureRelation at hrel
  rw [Real.log_div (M.K_pos T₂ hT₂).ne' (M.K_pos T₁ hT₁).ne'] at hrel
  unfold shiftedLogK logK
  have key : Real.log (M.K T₂) - Real.log (M.K T₁) =
      (h / M.constants.R) * T₁⁻¹ - (h / M.constants.R) * T₂⁻¹ := by
    rw [hrel]
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    have h1 : T₁ ≠ 0 := hT₁.ne'
    have h2 : T₂ ≠ 0 := hT₂.ne'
    field_simp
    ring
  linarith

/-- The two-temperature relation holds iff the shifted logarithm agrees at `T₁` and `T₂`
    (direction `equality → relation`).
    / 两温度关系成立当且仅当移位对数在 $T_1$、$T_2$ 处相等（本引理为「相等 → 关系」方向）。 -/
theorem twoTemperatureRelation_of_shiftedLogK_eq (M : VanHoffModel) (h T₁ T₂ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (heq : M.shiftedLogK h T₁ = M.shiftedLogK h T₂) :
    M.TwoTemperatureRelation h T₁ T₂ := by
  unfold TwoTemperatureRelation
  rw [Real.log_div (M.K_pos T₂ hT₂).ne' (M.K_pos T₁ hT₁).ne']
  unfold shiftedLogK logK at heq
  have key : Real.log (M.K T₂) - Real.log (M.K T₁) =
      (h / M.constants.R) * T₁⁻¹ - (h / M.constants.R) * T₂⁻¹ := by linarith
  rw [key]
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have h1 : T₁ ≠ 0 := hT₁.ne'
  have h2 : T₂ ≠ 0 := hT₂.ne'
  field_simp
  ring

/-- If `ΔrH° ≡ h` on `[T₁, T₂]` with `0 < T₁ < T₂`, the shifted logarithm has the same value
    at both endpoints.
    / 若 $\Delta_rH^\circ\equiv h$ 于 $[T_1,T_2]$ 且 $0<T_1<T_2$，则移位对数在两端点取值相同。 -/
theorem shiftedLogK_eq_of_constant_enthalpy (M : VanHoffModel) (h T₁ T₂ : ℝ)
    (hT₁ : 0 < T₁) (hlt : T₁ < T₂) (hconst : M.ConstantEnthalpyOn h T₁ T₂) :
    M.shiftedLogK h T₁ = M.shiftedLogK h T₂ := by
  have hfc : ContinuousOn (M.shiftedLogK h) (Set.Icc T₁ T₂) := by
    intro x hx
    exact (M.shiftedLogK_hasDerivAt h x (lt_of_lt_of_le hT₁ hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (M.shiftedLogK h) (M.shiftedLogKDeriv h)
    hlt hfc (fun x hx => M.shiftedLogK_hasDerivAt h x (lt_trans hT₁ hx.1))
  have hΔ : M.ΔH c = h := hconst c (le_of_lt hc.1) (le_of_lt hc.2)
  have hz : M.shiftedLogKDeriv h c = 0 := by
    unfold shiftedLogKDeriv
    rw [hΔ, sub_self, zero_div]
  rw [hz] at hslope
  have hne : T₂ - T₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub : M.shiftedLogK h T₂ - M.shiftedLogK h T₁ = 0 :=
    (div_eq_zero_iff.mp hslope.symm).resolve_right hne
  linarith

/-- Integrated van't Hoff relation: if `ΔrH°` is independent of `T` on `[T₁, T₂]`, then
    `ln[K°(T₂)/K°(T₁)] = -(h/R)(1/T₂ - 1/T₁)`.
    / van't Hoff 积分形式：若 $\Delta_rH^\circ$ 在 $[T_1,T_2]$ 内不依赖 $T$，则
    $\ln[K^\circ(T_2)/K^\circ(T_1)]=-(h/R)(1/T_2-1/T_1)$。 -/
theorem twoTemperatureRelation_of_constant_enthalpy (M : VanHoffModel) (h T₁ T₂ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) (hconst : M.ConstantEnthalpyOn h T₁ T₂) :
    M.TwoTemperatureRelation h T₁ T₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · unfold TwoTemperatureRelation
    rw [div_self (M.K_pos T₁ hT₁).ne', Real.log_one]
    ring
  · exact M.twoTemperatureRelation_of_shiftedLogK_eq h T₁ T₂ hT₁ (lt_trans hT₁ hlt)
      (M.shiftedLogK_eq_of_constant_enthalpy h T₁ T₂ hT₁ hlt hconst)

/-- Converse of the integrated form: if the constant-enthalpy two-temperature relation holds for
    every pair of positive temperatures, then `ΔrH°(T) = h` for every `T > 0`.
    / 积分形式的逆命题：若恒焓两温度关系对每一对正温度都成立，则对每个 $T>0$ 有
    $\Delta_rH^\circ(T)=h$。 -/
theorem enthalpy_const_of_exact_integrated (M : VanHoffModel) (h : ℝ)
    (hex : M.ConstantEnthalpyIntegrated h) : ∀ T, 0 < T → M.ΔH T = h := by
  intro T₀ hT₀
  have hconst : ∀ T, 0 < T → M.shiftedLogK h T = M.shiftedLogK h T₀ := by
    intro T hT
    rcases lt_trichotomy T T₀ with hlt | rfl | hgt
    · exact M.shiftedLogK_eq_of_twoTemperatureRelation h T T₀ hT hT₀ (hex T T₀ hT hlt)
    · rfl
    · exact (M.shiftedLogK_eq_of_twoTemperatureRelation h T₀ T hT₀ hT (hex T₀ T hT₀ hgt)).symm
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds T₀ := isOpen_Ioi.mem_nhds hT₀
  have hev : M.shiftedLogK h =ᶠ[nhds T₀] fun _ => M.shiftedLogK h T₀ := by
    filter_upwards [hmem] with x hx
    exact hconst x hx
  have hc : HasDerivAt (fun _ : ℝ => M.shiftedLogK h T₀) 0 T₀ := hasDerivAt_const T₀ (M.shiftedLogK h T₀)
  have hd0 : HasDerivAt (M.shiftedLogK h) 0 T₀ := hc.congr_of_eventuallyEq hev
  have hd1 : HasDerivAt (M.shiftedLogK h) (M.shiftedLogKDeriv h T₀) T₀ :=
    M.shiftedLogK_hasDerivAt h T₀ hT₀
  have e0 : deriv (M.shiftedLogK h) T₀ = 0 := hd0.deriv
  have e1 : deriv (M.shiftedLogK h) T₀ = M.shiftedLogKDeriv h T₀ := hd1.deriv
  have hz : M.shiftedLogKDeriv h T₀ = 0 := by rw [← e1, e0]
  unfold shiftedLogKDeriv at hz
  have hden : M.constants.R * T₀ ^ 2 ≠ 0 :=
    mul_ne_zero M.constants.R_ne_zero (pow_ne_zero 2 hT₀.ne')
  have hsub : M.ΔH T₀ - h = 0 := (div_eq_zero_iff.mp hz).resolve_right hden
  linarith

/-- The card's last sentence: when `ΔrH°` depends on `T`, the constant-enthalpy integrated form
    is not exact — it cannot hold for every pair of positive temperatures.
    / 卡片末句：当 $\Delta_rH^\circ$ 随 $T$ 变化时，恒焓积分式不再精确——它不可能对每一对正温度都成立。 -/
theorem not_exact_of_temperature_dependent_enthalpy (M : VanHoffModel) (h : ℝ)
    (hdep : ∃ T, 0 < T ∧ M.ΔH T ≠ h) : ¬ M.ConstantEnthalpyIntegrated h := by
  intro hex
  obtain ⟨T, hT, hne⟩ := hdep
  exact hne (M.enthalpy_const_of_exact_integrated h hex T hT)

/-- Under the Kirchhoff-type bridge, a nonzero heat-capacity change at `T₀` makes `ΔrH°`
    temperature dependent.
    / 在 Kirchhoff 型桥前提下，$T_0$ 处非零的热容变化使 $\Delta_rH^\circ$ 随温度变化。 -/
theorem enthalpy_dependent_of_kirchhoff (M : VanHoffModel) (Cp : HeatCapacityCurve)
    (hK : M.KirchhoffBridge Cp) (T₀ : ℝ) (hT₀ : 0 < T₀) (hCp : Cp.Cp T₀ ≠ 0) :
    ∃ T, 0 < T ∧ M.ΔH T ≠ M.ΔH T₀ := by
  by_contra h
  have h : ∀ T, 0 < T → M.ΔH T = M.ΔH T₀ := by
    intro T hT
    by_contra hne
    exact h ⟨T, hT, hne⟩
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds T₀ := isOpen_Ioi.mem_nhds hT₀
  have hev : M.ΔH =ᶠ[nhds T₀] fun _ => M.ΔH T₀ := by
    filter_upwards [hmem] with x hx
    exact h x hx
  have hc : HasDerivAt (fun _ : ℝ => M.ΔH T₀) 0 T₀ := hasDerivAt_const T₀ (M.ΔH T₀)
  have hd0 : HasDerivAt M.ΔH 0 T₀ := hc.congr_of_eventuallyEq hev
  have e0 : deriv M.ΔH T₀ = 0 := hd0.deriv
  have e1 : deriv M.ΔH T₀ = Cp.Cp T₀ := (hK T₀ hT₀).deriv
  exact hCp (by rw [← e1, e0])

/-- Significant heat-capacity change: under the Kirchhoff-type bridge with `ΔrCp°(T₀) ≠ 0`,
    the constant-enthalpy integrated form with `h = ΔrH°(T₀)` is not exact.
    / 热容变化显著：在 Kirchhoff 型桥前提且 $\Delta_rC_p^\circ(T_0)\ne0$ 时，
    取 $h=\Delta_rH^\circ(T_0)$ 的恒焓积分式不再精确。 -/
theorem not_exact_of_kirchhoff (M : VanHoffModel) (Cp : HeatCapacityCurve)
    (hK : M.KirchhoffBridge Cp) (T₀ : ℝ) (hT₀ : 0 < T₀) (hCp : Cp.Cp T₀ ≠ 0) :
    ¬ M.ConstantEnthalpyIntegrated (M.ΔH T₀) :=
  M.not_exact_of_temperature_dependent_enthalpy (M.ΔH T₀)
    (M.enthalpy_dependent_of_kirchhoff Cp hK T₀ hT₀ hCp)

end VanHoffModel

end VANTHOFF
