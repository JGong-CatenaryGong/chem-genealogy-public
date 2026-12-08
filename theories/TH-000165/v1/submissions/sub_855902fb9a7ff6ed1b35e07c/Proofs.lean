/-
  TH-000165 — Arrhenius Temperature Dependence of Rate Constants
  Proofs module.

  The card's identities are proved here, in the card's own orientation.

  * `log_rateConstant`: taking logarithms of `k(T) = A e^{-Ea/(RT)}` gives
    `ln k = ln A - (Ea / R) (1 / T)` for `T > 0`.
  * `plot_eq_affine` / `plot_eq_response`: the same identity says that
    `ln k` is an affine function of `1/T` with slope `-Ea/R` and intercept
    `ln A`; `plot_eq_response` identifies this line with the shared kernel
    `AffineResponse` interface.
  * `two_point_plot_slope`: for two distinct temperatures the secant slope of
    the plot, `(ln k₂ - ln k₁)/(1/T₂ - 1/T₁)`, equals `-Ea/R`; the proof reuses
    the kernel lemma `AffineResponse.two_point_slope`.
  * `two_temperature_log_ratio`: `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`.
  * `two_temperature_ratio_exp`: the exponentiated two-temperature form
    `k₂/k₁ = exp(-(Ea/R)(1/T₂ - 1/T₁))`.
  * `activationEnergy_from_two_temperatures`: the card's two-temperature
    extraction formula `Ea = -R ln(k₂/k₁)/(1/T₂ - 1/T₁)`.
  * `arrhenius_slope_nonpos`: `Ea ≥ 0` makes the Arrhenius slope `-Ea/R`
    nonpositive.
  * `rateConstant_mono` / `rateConstant_strictMono`: for `Ea ≥ 0` (resp.
    `Ea > 0`) the rate constant is nondecreasing (resp. strictly increasing)
    in the absolute temperature.
  * `two_temperature_log_ratio_of_same_channel`: the two-temperature identity
    across two parameter sets holds exactly when they describe the same
    effective kinetic channel (`A`, `Ea`, `R` agree), which is the card's
    fitting-interval constancy hypothesis.

  No additional physics is assumed: `Ea ≥ 0` and `T > 0` are explicit
  hypotheses, `R > 0` and `A > 0` come from the kernel interface, and the
  identities are pure real analysis.

  理论卡 TH-000165 —— 速率常数的 Arrhenius 温度依赖，证明模块。

  本模块按理论卡自身的方向证明其恒等式。

  * `log_rateConstant`：对 `k(T) = A e^{-Ea/(RT)}` 取对数，得到 `T > 0` 时
    `ln k = ln A - (Ea / R) (1 / T)`。
  * `plot_eq_affine` / `plot_eq_response`：同一恒等式表明 `ln k` 是 `1/T` 的
    仿射函数，斜率为 `-Ea/R`、截距为 `ln A`；`plot_eq_response` 把这条直线
    与共享 kernel 的 `AffineResponse` 接口对应起来。
  * `two_point_plot_slope`：两个不同温度下，图的割线斜率
    `(ln k₂ - ln k₁)/(1/T₂ - 1/T₁)` 等于 `-Ea/R`；证明复用 kernel 引理
    `AffineResponse.two_point_slope`。
  * `two_temperature_log_ratio`：`ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`。
  * `two_temperature_ratio_exp`：指数化的两温度形式
    `k₂/k₁ = exp(-(Ea/R)(1/T₂ - 1/T₁))`。
  * `activationEnergy_from_two_temperatures`：理论卡的两温度求活化能公式
    `Ea = -R ln(k₂/k₁)/(1/T₂ - 1/T₁)`。
  * `arrhenius_slope_nonpos`：`Ea ≥ 0` 使 Arrhenius 斜率 `-Ea/R` 非正。
  * `rateConstant_mono` / `rateConstant_strictMono`：`Ea ≥ 0`（分别 `Ea > 0`）
    时，速率常数对绝对温度单调不减（分别严格递增）。
  * `two_temperature_log_ratio_of_same_channel`：当两组参数描述同一有效动力学
    通道（`A`、`Ea`、`R` 相同）时，两温度恒等式成立；这正是理论卡的拟合区间
    恒定假设。

  不引入额外的物理前提：`Ea ≥ 0` 与 `T > 0` 是显式假设，`R > 0`、`A > 0` 来自
  kernel 接口，全部恒等式都是纯实分析。
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arrhenius

open ChemLean.Kernel

/-- Logarithmic form of the Arrhenius equation:
    `ln k(T) = ln A - (Ea / R) * (1 / T)` for `T > 0`. -/
theorem log_rateConstant (M : ArrheniusInterface) {T : ℝ} (hT : 0 < T) :
    Real.log (M.rateConstant T) = Real.log M.A - (M.Ea / M.constants.R) * (1 / T) := by
  have hA : M.A ≠ 0 := ne_of_gt M.A_pos
  have hexp : Real.exp (-(M.Ea / (M.constants.R * T))) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have hRT : M.constants.R * T ≠ 0 :=
    mul_ne_zero M.constants.R_ne_zero (ne_of_gt hT)
  have hdiv : M.Ea / (M.constants.R * T) = (M.Ea / M.constants.R) * (1 / T) := by
    field_simp [hRT, M.constants.R_ne_zero, ne_of_gt hT]
  rw [rateConstant_eq, Real.log_mul hA hexp, Real.log_exp, hdiv]
  ring

/-- The Arrhenius plot is affine: `ln k = slope * (1/T) + intercept` with
    slope `-Ea/R` and intercept `ln A`. -/
theorem plot_eq_affine (M : ArrheniusInterface) {T : ℝ} (hT : 0 < T) :
    logRateConstant M T = plotSlope M * inverseTemperature T + plotIntercept M := by
  unfold logRateConstant plotSlope inverseTemperature plotIntercept
  rw [log_rateConstant M hT]
  ring

/-- The Arrhenius line is the shared-kernel affine response at `x = 1/T`. -/
theorem plot_eq_response (M : ArrheniusInterface) {T : ℝ} (hT : 0 < T) :
    logRateConstant M T = (plotLine M).response (inverseTemperature T) := by
  rw [plot_eq_affine M hT]
  rfl

/-- Distinct positive temperatures give distinct abscissae `1/T`. -/
theorem inverseTemperature_ne {T₁ T₂ : ℝ} (hT : T₁ ≠ T₂) :
    inverseTemperature T₁ ≠ inverseTemperature T₂ := by
  intro h
  apply hT
  have h' : T₁⁻¹ = T₂⁻¹ := by
    simpa [inverseTemperature, one_div] using h
  exact inv_injective h'

/-- Two-point slope of the Arrhenius plot: over two distinct temperatures the
    secant slope of `ln k` against `1/T` equals `-Ea/R`. -/
theorem two_point_plot_slope (M : ArrheniusInterface) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hT : T₁ ≠ T₂) :
    (logRateConstant M T₂ - logRateConstant M T₁) /
        (inverseTemperature T₂ - inverseTemperature T₁) = plotSlope M := by
  have hx : inverseTemperature T₁ ≠ inverseTemperature T₂ := inverseTemperature_ne hT
  have hker := AffineResponse.two_point_slope (plotLine M)
    (x₁ := inverseTemperature T₁) (x₂ := inverseTemperature T₂) hx
  rw [← plot_eq_response M h₂, ← plot_eq_response M h₁] at hker
  simpa [plotLine] using hker

/-- Two-temperature form of the Arrhenius equation:
    `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`. -/
theorem two_temperature_log_ratio (M : ArrheniusInterface) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    Real.log (rateRatio M T₁ T₂) =
      -(M.Ea / M.constants.R) * (inverseTemperature T₂ - inverseTemperature T₁) := by
  have hk1 : M.rateConstant T₁ ≠ 0 := ne_of_gt (M.rateConstant_pos T₁)
  have hk2 : M.rateConstant T₂ ≠ 0 := ne_of_gt (M.rateConstant_pos T₂)
  unfold rateRatio
  rw [Real.log_div hk2 hk1, log_rateConstant M h₂, log_rateConstant M h₁]
  unfold inverseTemperature
  ring

/-- Exponentiated two-temperature form: `k₂/k₁ = exp(-(Ea/R)(1/T₂ - 1/T₁))`. -/
theorem two_temperature_ratio_exp (M : ArrheniusInterface) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    rateRatio M T₁ T₂ =
      Real.exp (-(M.Ea / M.constants.R) *
        (inverseTemperature T₂ - inverseTemperature T₁)) := by
  have hr : 0 < rateRatio M T₁ T₂ := rateRatio_pos M T₁ T₂
  calc
    rateRatio M T₁ T₂ = Real.exp (Real.log (rateRatio M T₁ T₂)) :=
      (Real.exp_log hr).symm
    _ = Real.exp (-(M.Ea / M.constants.R) *
          (inverseTemperature T₂ - inverseTemperature T₁)) := by
        rw [two_temperature_log_ratio M h₁ h₂]

/-- Two-temperature extraction of the molar activation energy:
    `Ea = -R ln(k₂/k₁) / (1/T₂ - 1/T₁)`. -/
theorem activationEnergy_from_two_temperatures (M : ArrheniusInterface) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hT : T₁ ≠ T₂) :
    M.Ea = -(M.constants.R * Real.log (rateRatio M T₁ T₂)) /
        (inverseTemperature T₂ - inverseTemperature T₁) := by
  have hx : inverseTemperature T₁ ≠ inverseTemperature T₂ := inverseTemperature_ne hT
  have hΔ : inverseTemperature T₂ - inverseTemperature T₁ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hx)
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hlog := two_temperature_log_ratio M h₁ h₂
  have hER : -(M.Ea / M.constants.R) =
      Real.log (rateRatio M T₁ T₂) /
        (inverseTemperature T₂ - inverseTemperature T₁) := by
    rw [hlog]
    field_simp [hΔ]
  calc
    M.Ea = -M.constants.R * (-(M.Ea / M.constants.R)) := by
      field_simp [hR]
    _ = -M.constants.R * (Real.log (rateRatio M T₁ T₂) /
          (inverseTemperature T₂ - inverseTemperature T₁)) := by rw [hER]
    _ = -(M.constants.R * Real.log (rateRatio M T₁ T₂)) /
          (inverseTemperature T₂ - inverseTemperature T₁) := by ring

/-- A nonnegative activation energy makes the Arrhenius slope nonpositive. -/
theorem arrhenius_slope_nonpos (M : ArrheniusInterface) (hEa : 0 ≤ M.Ea) :
    plotSlope M ≤ 0 := by
  unfold plotSlope
  have h : 0 ≤ M.Ea / M.constants.R := div_nonneg hEa (le_of_lt M.constants.R_pos)
  linarith

/-- With `Ea ≥ 0` the rate constant is nondecreasing in the absolute
    temperature. -/
theorem rateConstant_mono (M : ArrheniusInterface) (hEa : 0 ≤ M.Ea) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) :
    M.rateConstant T₁ ≤ M.rateConstant T₂ := by
  have hRT₁ : 0 < M.constants.R * T₁ := mul_pos M.constants.R_pos h₁
  have hRTle : M.constants.R * T₁ ≤ M.constants.R * T₂ :=
    mul_le_mul_of_nonneg_left h₁₂ (le_of_lt M.constants.R_pos)
  have hexp : Real.exp (-(M.Ea / (M.constants.R * T₁))) ≤
      Real.exp (-(M.Ea / (M.constants.R * T₂))) := by
    apply Real.exp_le_exp.mpr
    have hdiv : M.Ea / (M.constants.R * T₂) ≤ M.Ea / (M.constants.R * T₁) :=
      div_le_div_of_nonneg_left hEa hRT₁ hRTle
    linarith
  rw [rateConstant_eq, rateConstant_eq]
  exact mul_le_mul_of_nonneg_left hexp (le_of_lt M.A_pos)

/-- With `Ea > 0` the rate constant is strictly increasing in the absolute
    temperature. -/
theorem rateConstant_strictMono (M : ArrheniusInterface) (hEa : 0 < M.Ea) {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) :
    M.rateConstant T₁ < M.rateConstant T₂ := by
  have hRT₁ : 0 < M.constants.R * T₁ := mul_pos M.constants.R_pos h₁
  have hRTlt : M.constants.R * T₁ < M.constants.R * T₂ :=
    mul_lt_mul_of_pos_left h₁₂ M.constants.R_pos
  have hexp : Real.exp (-(M.Ea / (M.constants.R * T₁))) <
      Real.exp (-(M.Ea / (M.constants.R * T₂))) := by
    apply Real.exp_lt_exp.mpr
    have hdiv : M.Ea / (M.constants.R * T₂) < M.Ea / (M.constants.R * T₁) :=
      div_lt_div_of_pos_left hEa hRT₁ hRTlt
    linarith
  rw [rateConstant_eq, rateConstant_eq]
  exact mul_lt_mul_of_pos_left hexp M.A_pos

/-- The two-temperature identity is valid across two parameter sets precisely
    when they describe the same effective kinetic channel: equal `A`, `Ea` and
    `R`.  This exports the card's fitting-interval constancy hypothesis. -/
theorem two_temperature_log_ratio_of_same_channel (M₁ M₂ : ArrheniusInterface)
    (h : SameKineticChannel M₁ M₂) {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    Real.log (M₂.rateConstant T₂ / M₁.rateConstant T₁) =
      -(M₁.Ea / M₁.constants.R) * (inverseTemperature T₂ - inverseTemperature T₁) := by
  obtain ⟨hA, hE, hR⟩ := h
  have hk : M₂.rateConstant = M₁.rateConstant := by
    funext T
    unfold ArrheniusInterface.rateConstant
    rw [← hA, ← hE, ← hR]
  rw [hk]
  exact two_temperature_log_ratio M₁ h₁ h₂

end Arrhenius
