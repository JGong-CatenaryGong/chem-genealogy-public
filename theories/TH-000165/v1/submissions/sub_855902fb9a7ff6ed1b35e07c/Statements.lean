/-
  TH-000165 — Arrhenius Temperature Dependence of Rate Constants
  Statements module.

  This module states the card-level capstone in the card's own orientation and
  provides a concrete witness that the hypotheses are simultaneously satisfiable
  and that the formulas are non-vacuous.

  * `arrhenius_main` collects, for a single Arrhenius channel with `Ea ≥ 0` and
    two positive absolute temperatures `T₁ ≤ T₂`:
    the logarithmic form `ln k = ln A - (Ea/R)(1/T)`;
    the affine plot form with slope `-Ea/R` and intercept `ln A`;
    the identification with the shared-kernel `AffineResponse`;
    the slope value and its nonpositivity;
    the two-temperature form `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`;
    the exponentiated ratio form;
    the monotonicity `k(T₁) ≤ k(T₂)`;
    and the two-temperature extraction of `Ea`.
  * `witnessInterface` is the concrete model `A = 1`, `Ea = 1`, `R = 2` with the
    kernel-compatible positive constants `k_B = 1`, `N_A = 2`, `R = N_A k_B = 2`.
    At `T₁ = 1`, `T₂ = 2` every card identity evaluates to a nontrivial number:
    `ln k(1) = -1/2`, `ln(k(2)/k(1)) = 1/4`, `k(2)/k(1) = e^{1/4}`,
    `k(1) < k(2)`, slope `-1/2`, intercept `0`, and the extracted activation
    energy is `1`.
  * `witness_main` gathers those evaluations; `witness_capstone` instantiates
    `arrhenius_main` at the witness, showing the hypotheses of the capstone are
    satisfiable simultaneously.

  理论卡 TH-000165 —— 速率常数的 Arrhenius 温度依赖，陈述模块。

  本模块按理论卡自身的方向陈述总定理，并给出具体见证，说明假设可同时满足、公式
  非空。

  * `arrhenius_main` 对单一 Arrhenius 通道、`Ea ≥ 0` 与两个正绝对温度
    `T₁ ≤ T₂` 汇集：对数形式 `ln k = ln A - (Ea/R)(1/T)`；斜率为 `-Ea/R`、
    截距为 `ln A` 的仿射图形式；与共享 kernel `AffineResponse` 的对应；斜率值
    及其非正性；两温度形式 `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`；指数化比值形式；
    单调性 `k(T₁) ≤ k(T₂)`；以及两温度求 `Ea` 的公式。
  * `witnessInterface` 是具体模型 `A = 1`、`Ea = 1`、`R = 2`，配以与 kernel
    兼容的正常数 `k_B = 1`、`N_A = 2`、`R = N_A k_B = 2`。在 `T₁ = 1`、
    `T₂ = 2` 处每条理论卡恒等式都求值为非平凡数值：`ln k(1) = -1/2`、
    `ln(k(2)/k(1)) = 1/4`、`k(2)/k(1) = e^{1/4}`、`k(1) < k(2)`、斜率
    `-1/2`、截距 `0`，求得的活化能为 `1`。
  * `witness_main` 汇集这些求值；`witness_capstone` 在见证处实例化
    `arrhenius_main`，说明总定理的假设可同时满足。
-/
import Proofs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arrhenius

open ChemLean.Kernel

/-- Capstone of the Arrhenius theory.  For one effective kinetic channel with
    `A > 0`, `Ea ≥ 0`, `R > 0` and two positive absolute temperatures
    `T₁ ≤ T₂`, the card's identities hold simultaneously. -/
theorem arrhenius_main (M : ArrheniusInterface) (hEa : 0 ≤ M.Ea)
    {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) (h₁₂ : T₁ ≤ T₂) :
    (Real.log (M.rateConstant T₁) = Real.log M.A - (M.Ea / M.constants.R) * (1 / T₁)) ∧
    (logRateConstant M T₁ = plotSlope M * inverseTemperature T₁ + plotIntercept M) ∧
    (logRateConstant M T₁ = (plotLine M).response (inverseTemperature T₁)) ∧
    (plotSlope M = -(M.Ea / M.constants.R)) ∧
    plotSlope M ≤ 0 ∧
    (Real.log (rateRatio M T₁ T₂) =
      -(M.Ea / M.constants.R) * (inverseTemperature T₂ - inverseTemperature T₁)) ∧
    (rateRatio M T₁ T₂ =
      Real.exp (-(M.Ea / M.constants.R) *
        (inverseTemperature T₂ - inverseTemperature T₁))) ∧
    M.rateConstant T₁ ≤ M.rateConstant T₂ ∧
    (T₁ ≠ T₂ → M.Ea =
      -(M.constants.R * Real.log (rateRatio M T₁ T₂)) /
        (inverseTemperature T₂ - inverseTemperature T₁)) := by
  refine ⟨log_rateConstant M h₁, plot_eq_affine M h₁, plot_eq_response M h₁, rfl,
    arrhenius_slope_nonpos M hEa, two_temperature_log_ratio M h₁ h₂,
    two_temperature_ratio_exp M h₁ h₂, rateConstant_mono M hEa h₁ h₁₂, ?_⟩
  intro hT
  exact activationEnergy_from_two_temperatures M h₁ h₂ hT

/-! ### Concrete witness -/

/-- Positive physical constants for the witness: `R = 2`, `F = 1`, `k_B = 1`,
    `N_A = 2`, `e = 1/2`, `h = 1`, `c = 1`, with `R = N_A k_B` and
    `F = N_A e` as required by the kernel interface. -/
noncomputable def witnessConstants : PhysicalConstants where
  R := 2
  F := 1
  kB := 1
  NA := 2
  eCharge := 1 / 2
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

/-- Witness Arrhenius channel: frequency factor `A = 1` and molar activation
    energy `Ea = 1` in coherent units. -/
noncomputable def witnessInterface : ArrheniusInterface where
  constants := witnessConstants
  A := 1
  A_pos := by norm_num
  Ea := 1

/-- Witness rate constant at `T = 1`: `k(1) = e^{-1/2}`. -/
theorem witness_rateConstant_one :
    witnessInterface.rateConstant 1 = Real.exp (-(1 / 2)) := by
  simp [ArrheniusInterface.rateConstant, witnessInterface, witnessConstants]

/-- Witness rate constant at `T = 2`: `k(2) = e^{-1/4}`. -/
theorem witness_rateConstant_two :
    witnessInterface.rateConstant 2 = Real.exp (-(1 / 4)) := by
  norm_num [ArrheniusInterface.rateConstant, witnessInterface, witnessConstants]

/-- Logarithmic form at the witness, `T = 1`: `ln k(1) = -1/2`. -/
theorem witness_log_one :
    Real.log (witnessInterface.rateConstant 1) = -(1 / 2) := by
  rw [witness_rateConstant_one, Real.log_exp]

/-- The witness strictly increases: `k(1) < k(2)`, a non-definitional check that
    the monotonicity statement is not vacuous. -/
theorem witness_strictMono :
    witnessInterface.rateConstant 1 < witnessInterface.rateConstant 2 := by
  have hEa : 0 < witnessInterface.Ea := by simp [witnessInterface]
  exact rateConstant_strictMono witnessInterface hEa (by norm_num) (by norm_num)

/-- The witness also satisfies the non-strict monotonicity bound `k(1) ≤ k(2)`. -/
theorem witness_mono :
    witnessInterface.rateConstant 1 ≤ witnessInterface.rateConstant 2 := by
  have hEa : 0 ≤ witnessInterface.Ea := by norm_num [witnessInterface]
  exact rateConstant_mono witnessInterface hEa (by norm_num) (by norm_num)

/-- Two-temperature logarithmic ratio at the witness:
    `ln(k(2)/k(1)) = 1/4`. -/
theorem witness_log_ratio :
    Real.log (rateRatio witnessInterface 1 2) = 1 / 4 := by
  rw [two_temperature_log_ratio witnessInterface (T₁ := 1) (T₂ := 2)
    (by norm_num) (by norm_num)]
  norm_num [inverseTemperature, witnessInterface, witnessConstants]

/-- Exponentiated two-temperature ratio at the witness:
    `k(2)/k(1) = e^{1/4}`. -/
theorem witness_ratio_exp :
    rateRatio witnessInterface 1 2 = Real.exp (1 / 4) := by
  rw [two_temperature_ratio_exp witnessInterface (T₁ := 1) (T₂ := 2)
    (by norm_num) (by norm_num)]
  congr 1
  norm_num [inverseTemperature, witnessInterface, witnessConstants]

/-- Affine plot value at the witness, `T = 1`:
    `ln k(1) = slope * (1/1) + intercept = -1/2`. -/
theorem witness_affine_value :
    logRateConstant witnessInterface 1 = -(1 / 2) := by
  rw [plot_eq_affine witnessInterface (T := 1) (by norm_num)]
  simp [plotSlope, plotIntercept, inverseTemperature, witnessInterface,
    witnessConstants]

/-- Two-point plot slope at the witness: `(ln k(2) - ln k(1))/(1/2 - 1) = -1/2`. -/
theorem witness_two_point_slope :
    (logRateConstant witnessInterface 2 - logRateConstant witnessInterface 1) /
        (inverseTemperature 2 - inverseTemperature 1) = -(1 / 2) := by
  rw [two_point_plot_slope witnessInterface (T₁ := 1) (T₂ := 2)
    (by norm_num) (by norm_num) (by norm_num)]
  simp [plotSlope, witnessInterface, witnessConstants]

/-- The witness slope is `-Ea/R = -1/2`. -/
theorem witness_plotSlope : plotSlope witnessInterface = -(1 / 2) := by
  simp [plotSlope, witnessInterface, witnessConstants]

/-- The witness intercept is `ln A = ln 1 = 0`. -/
theorem witness_plotIntercept : plotIntercept witnessInterface = 0 := by
  simp [plotIntercept, witnessInterface]

/-- Two-temperature extraction formula at the witness reproduces `Ea = 1`. -/
theorem witness_activationEnergy :
    -(witnessInterface.constants.R *
        Real.log (rateRatio witnessInterface 1 2)) /
      (inverseTemperature 2 - inverseTemperature 1) = 1 := by
  rw [← activationEnergy_from_two_temperatures witnessInterface (T₁ := 1) (T₂ := 2)
    (by norm_num) (by norm_num) (by norm_num)]
  simp [witnessInterface]

/-- Non-vacuity check: at the witness every card-level quantity takes a
    nontrivial value, and the strict inequality `k(1) < k(2)` is genuine. -/
theorem witness_main :
    (Real.log (witnessInterface.rateConstant 1) = -(1 / 2)) ∧
    (witnessInterface.rateConstant 1 < witnessInterface.rateConstant 2) ∧
    (Real.log (rateRatio witnessInterface 1 2) = 1 / 4) ∧
    (rateRatio witnessInterface 1 2 = Real.exp (1 / 4)) ∧
    (plotSlope witnessInterface = -(1 / 2)) ∧
    (plotIntercept witnessInterface = 0) ∧
    (witnessInterface.Ea = 1) ∧
    (0 ≤ witnessInterface.Ea) ∧
    (0 < (1 : ℝ)) ∧ (0 < (2 : ℝ)) ∧ (1 : ℝ) ≤ 2 := by
  refine ⟨witness_log_one, witness_strictMono, witness_log_ratio, witness_ratio_exp,
    witness_plotSlope, witness_plotIntercept, rfl, ?_, by norm_num, by norm_num,
    by norm_num⟩
  rw [show witnessInterface.Ea = 1 from rfl]
  norm_num

/-- Satisfiability of the capstone hypotheses, and the capstone instantiated at
    the witness.  This is the non-vacuity check for `arrhenius_main`. -/
theorem witness_capstone :
    (Real.log (witnessInterface.rateConstant 1) =
        Real.log witnessInterface.A -
          (witnessInterface.Ea / witnessInterface.constants.R) * (1 / 1)) ∧
    (logRateConstant witnessInterface 1 =
        plotSlope witnessInterface * inverseTemperature 1 +
          plotIntercept witnessInterface) ∧
    (logRateConstant witnessInterface 1 =
        (plotLine witnessInterface).response (inverseTemperature 1)) ∧
    (plotSlope witnessInterface =
        -(witnessInterface.Ea / witnessInterface.constants.R)) ∧
    plotSlope witnessInterface ≤ 0 ∧
    (Real.log (rateRatio witnessInterface 1 2) =
        -(witnessInterface.Ea / witnessInterface.constants.R) *
          (inverseTemperature 2 - inverseTemperature 1)) ∧
    (rateRatio witnessInterface 1 2 =
        Real.exp (-(witnessInterface.Ea / witnessInterface.constants.R) *
          (inverseTemperature 2 - inverseTemperature 1))) ∧
    witnessInterface.rateConstant 1 ≤ witnessInterface.rateConstant 2 ∧
    ((1 : ℝ) ≠ 2 → witnessInterface.Ea =
        -(witnessInterface.constants.R *
            Real.log (rateRatio witnessInterface 1 2)) /
          (inverseTemperature 2 - inverseTemperature 1)) :=
  arrhenius_main witnessInterface (by simp [witnessInterface])
    (T₁ := 1) (T₂ := 2) (by norm_num) (by norm_num) (by norm_num)

end Arrhenius
