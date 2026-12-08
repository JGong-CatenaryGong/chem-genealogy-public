/-
  ADIABAT — normalized witness and isothermal contrast.

  This file builds a concrete model of `ReversibleAdiabaticIdealGas` with
  `R = 1`, `n = 1`, `C_V = 2`, `γ = 3/2`, `T(t) = exp(-t/2)`,
  `V(t) = exp(t)`, `p(t) = exp(-3t/2)`.  The model is used only to show that
  the general theory is inhabited and that its invariants have non-vacuous
  numerical content; it is not a physical SI calibration.

  The same witness shows the qualitative distinction from an isothermal
  process: at the expanded volume `V(1) = e`, the adiabatic pressure
  `exp(-3/2)` is strictly below the isothermal pressure `exp(-1)`.

  本文件构造 `ReversibleAdiabaticIdealGas` 的一个具体模型，取 `R = 1`、
  `n = 1`、`C_V = 2`、`γ = 3/2`、`T(t) = exp(-t/2)`、`V(t) = exp(t)`、
  `p(t) = exp(-3t/2)`。该模型只用于说明一般理论非空、其不变量具有非平凡
  数值内容，不是物理 SI 标定。同一见证也展示与等温过程的定性区别：在膨胀
  后体积 `V(1) = e` 处，绝热压力 `exp(-3/2)` 严格低于等温压力 `exp(-1)`。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ADIABAT

open ChemLean.Kernel

theorem exampleT_diff : Differentiable ℝ exampleT := by
  unfold exampleT
  exact Real.differentiable_exp.comp (differentiable_id.const_mul (-(1/2)))

theorem exampleV_diff : Differentiable ℝ exampleV := by
  unfold exampleV
  exact Real.differentiable_exp

/-- Derivative of the witness temperature: `T'(t) = -(1/2) T(t)`.

见证温度的导数：`T'(t) = -(1/2) T(t)`。 -/
theorem exampleT_deriv (t : ℝ) : deriv exampleT t = -(1/2) * exampleT t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-(1/2) * s))
      (Real.exp (-(1/2) * t) * (-(1/2))) t :=
    HasDerivAt.comp t (Real.hasDerivAt_exp (-(1/2) * t))
      (hasDerivAt_const_mul (-(1/2)) : HasDerivAt (fun s : ℝ => -(1/2) * s) (-(1/2)) t)
  change deriv (fun s : ℝ => Real.exp (-(1/2) * s)) t =
    -(1/2) * Real.exp (-(1/2) * t)
  rw [h.deriv]
  ring

/-- Derivative of the witness volume: `V'(t) = V(t)`.

见证体积的导数：`V'(t) = V(t)`。 -/
theorem exampleV_deriv (t : ℝ) : deriv exampleV t = exampleV t := by
  have h : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  change deriv Real.exp t = Real.exp t
  rw [h.deriv]

/-- Derivative of the witness pressure: `p'(t) = -(3/2) p(t)`.

见证压力的导数：`p'(t) = -(3/2) p(t)`。 -/
theorem exampleP_deriv (t : ℝ) : deriv exampleP t = -(3/2) * exampleP t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-(3/2) * s))
      (Real.exp (-(3/2) * t) * (-(3/2))) t :=
    HasDerivAt.comp t (Real.hasDerivAt_exp (-(3/2) * t))
      (hasDerivAt_const_mul (-(3/2)) : HasDerivAt (fun s : ℝ => -(3/2) * s) (-(3/2)) t)
  change deriv (fun s : ℝ => Real.exp (-(3/2) * s)) t =
    -(3/2) * Real.exp (-(3/2) * t)
  rw [h.deriv]
  ring

/-- Derivative of the witness internal energy: `U'(t) = -T(t)`.

见证内能的导数：`U'(t) = -T(t)`。 -/
theorem exampleU_deriv (t : ℝ) : deriv exampleU t = -exampleT t := by
  have h : HasDerivAt (fun s : ℝ => (2:ℝ) * exampleT s)
      (2 * deriv exampleT t) t :=
    HasDerivAt.const_mul (2:ℝ) ((exampleT_diff t).hasDerivAt)
  change deriv (fun s : ℝ => (2:ℝ) * exampleT s) t = -exampleT t
  rw [h.deriv, exampleT_deriv]
  ring

/-- The witness satisfies `p V = T`, the ideal-gas law with `n = R = 1`.

见证满足 `p V = T`，即 `n = R = 1` 的理想气体状态方程。 -/
theorem examplePV (t : ℝ) : exampleP t * exampleV t = exampleT t := by
  simp only [exampleP, exampleV, exampleT]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The normalized witness model.

归一化见证模型。 -/
noncomputable def exampleModel : ReversibleAdiabaticIdealGas where
  constants := unitConstants
  n := 1
  n_pos := by norm_num
  C_V := 2
  C_V_pos := by norm_num
  gamma := 3/2
  gamma_eq := by norm_num [unitConstants]
  state := exampleState
  ideal_gas := by
    intro t
    simp only [exampleState, unitConstants]
    rw [examplePV]
    ring
  internal_energy := by
    intro t
    simp only [exampleState, exampleU, exampleT]
    ring
  reversible_adiabatic := by
    intro t
    simp only [exampleState]
    change deriv exampleU t = - exampleP t * deriv exampleV t
    rw [exampleU_deriv, exampleV_deriv, ← examplePV]
    ring
  T_diff := by
    simpa only [exampleState] using exampleT_diff
  V_diff := by
    simpa only [exampleState] using exampleV_diff

@[simp] theorem exampleModel_T (t : ℝ) : (exampleModel.state t).T = exampleT t := rfl
@[simp] theorem exampleModel_V (t : ℝ) : (exampleModel.state t).V = exampleV t := rfl
@[simp] theorem exampleModel_P (t : ℝ) : (exampleModel.state t).P = exampleP t := rfl
@[simp] theorem exampleModel_gamma : exampleModel.gamma = (3:ℝ)/2 := rfl

/-- At the witness endpoint `t = 1`, `T V^(γ-1) = 1`.

在见证端点 `t = 1` 处，`T V^(γ-1) = 1`。 -/
theorem example_product_one :
    (exampleModel.state 1).T * (exampleModel.state 1).V ^ (exampleModel.gamma - 1) = 1 := by
  rw [exampleModel_T, exampleModel_V, exampleModel_gamma]
  simp only [exampleT, exampleV]
  norm_num
  rw [← Real.exp_add]
  norm_num

/-- At the witness initial point `t = 0`, `T V^(γ-1) = 1`.

在见证初始点 `t = 0` 处，`T V^(γ-1) = 1`。 -/
theorem example_product_zero :
    (exampleModel.state 0).T * (exampleModel.state 0).V ^ (exampleModel.gamma - 1) = 1 := by
  rw [exampleModel_T, exampleModel_V, exampleModel_gamma]
  simp only [exampleT, exampleV]
  norm_num

/-- The witness temperature is not constant between `t = 0` and `t = 1`.

见证温度在 `t = 0` 与 `t = 1` 之间不是常数。 -/
theorem example_T_ne : (exampleModel.state 1).T ≠ (exampleModel.state 0).T := by
  rw [exampleModel_T, exampleModel_T]
  simp only [exampleT]
  norm_num

/-- The witness volume is not constant between `t = 0` and `t = 1`.

见证体积在 `t = 0` 与 `t = 1` 之间不是常数。 -/
theorem example_V_ne : (exampleModel.state 1).V ≠ (exampleModel.state 0).V := by
  rw [exampleModel_V, exampleModel_V]
  simp only [exampleV]
  norm_num

/-- Non-vacuity/nontriviality witness: the model has a genuine expansion with
changing temperature and volume, and its `T V^(γ-1)` invariant remains `1` at
both endpoints.  This is a numerical consequence, not a definitional unfolding.

非空性/非平凡性见证：模型存在真实的膨胀过程，温度与体积都改变，而其
`T V^(γ-1)` 不变量在两个端点都保持为 `1`。这是数值推论，不是定义展开。 -/
theorem example_process_witness :
    (exampleModel.state 0).T = 1 ∧
    (exampleModel.state 0).V = 1 ∧
    (exampleModel.state 1).T = Real.exp (-(1/2)) ∧
    (exampleModel.state 1).V = Real.exp 1 ∧
    (exampleModel.state 1).T ≠ (exampleModel.state 0).T ∧
    (exampleModel.state 1).V ≠ (exampleModel.state 0).V ∧
    (exampleModel.state 1).T * (exampleModel.state 1).V ^ (exampleModel.gamma - 1) =
      (exampleModel.state 0).T * (exampleModel.state 0).V ^ (exampleModel.gamma - 1) := by
  refine ⟨?_, ?_, ?_, ?_, example_T_ne, example_V_ne, ?_⟩
  · rw [exampleModel_T]; simp [exampleT]
  · rw [exampleModel_V]; simp [exampleV]
  · rw [exampleModel_T]; simp [exampleT]
  · rw [exampleModel_V]; simp [exampleV]
  · rw [example_product_one, example_product_zero]

/-- Numerical check of the second invariant at the witness endpoint:
`p V^γ = 1` at `t = 1`.

第二种不变量在见证端点的数值检查：`t = 1` 时 `p V^γ = 1`。 -/
theorem normalized_witness_pV_gamma :
    (exampleModel.state 1).P * (exampleModel.state 1).V ^ exampleModel.gamma = 1 := by
  rw [exampleModel_P, exampleModel_V, exampleModel_gamma]
  simp only [exampleP, exampleV]
  norm_num
  rw [← Real.exp_add]
  norm_num

/-- Numerical check of the third invariant at the witness endpoint:
`T^γ p^(1-γ) = 1` at `t = 1`.

第三种不变量在见证端点的数值检查：`t = 1` 时 `T^γ p^(1-γ) = 1`。 -/
theorem normalized_witness_Tp_gamma :
    (exampleModel.state 1).T ^ exampleModel.gamma *
      (exampleModel.state 1).P ^ (1 - exampleModel.gamma) = 1 := by
  rw [exampleModel_T, exampleModel_P, exampleModel_gamma]
  simp only [exampleT, exampleP]
  norm_num
  rw [Real.rpow_def_of_pos (Real.exp_pos (-(1/2))) ((3:ℝ)/2), Real.log_exp]
  rw [Real.rpow_def_of_pos (Real.exp_pos (-(3/2))) (-(1/2)), Real.log_exp]
  rw [← Real.exp_add]
  norm_num

/-- Numerical contrast with the isothermal process at the same expanded volume:
`p_adiabatic(1) = exp(-3/2) < exp(-1) = p_isothermal(1)`.

在同一膨胀后体积处与等温过程的数值对比：
`p_绝热(1) = exp(-3/2) < exp(-1) = p_等温(1)`。 -/
theorem example_adiabatic_below_isothermal :
    (exampleModel.state 1).P < isothermalPressure 1 := by
  simp only [exampleModel, exampleState, exampleP, isothermalPressure]
  rw [Real.exp_lt_exp]
  norm_num

end ADIABAT
