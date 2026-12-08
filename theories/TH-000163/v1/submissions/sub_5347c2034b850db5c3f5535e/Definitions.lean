/-
  ADIABAT — definitions for reversible adiabatic relations of ideal gases.

  The card considers a fixed amount `n` of ideal gas undergoing a quasi-static,
  reversible, adiabatic process.  Along the process the pressure, volume and
  temperature are differentiable functions of a real parameter, the equation
  of state is `p V = n R T`, the internal energy is `U = n C_V T` with constant
  molar heat capacity `C_V`, and the reversible adiabatic energy balance is
  `dU = -p dV`.  The heat-capacity ratio is `γ = 1 + R/C_V`.

  These are exactly the card's premises.  They are stored as public fields of
  `ReversibleAdiabaticIdealGas`, so every theorem below is explicitly
  conditional on them.  In particular, the model deliberately excludes
  irreversible adiabatic expansion and nonideal equations of state.

  本文件给出理想气体可逆绝热关系的定义。卡片考虑固定量 `n` 的理想气体经历
  准静态、可逆、绝热过程。沿过程压力、体积与温度是实参数的可微函数，状态
  方程为 `p V = n R T`，内能为 `U = n C_V T`（摩尔定容热容 `C_V` 恒定），
  可逆绝热能量平衡为 `dU = -p dV`，热容比为 `γ = 1 + R/C_V`。这些正是卡片
  的前提，并作为 `ReversibleAdiabaticIdealGas` 的公开字段保存，因此以下
  所有定理都显式地以这些前提为条件。模型有意排除不可逆绝热膨胀与非理想
  状态方程。
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ADIABAT

open ChemLean.Kernel

/-- A reversible, quasi-static, adiabatic process of a fixed amount of ideal gas.

The process is parameterized by `ℝ`.  The fields are the card's premises:

* `constants.R` is the molar gas constant `R > 0`;
* `n > 0` is the fixed amount of substance;
* `C_V > 0` is the constant molar heat capacity at constant volume;
* `gamma = 1 + R / C_V` is the heat-capacity ratio;
* `state t` is the thermodynamic state at parameter `t`, reusing the kernel
  `ThermoState` (`T`, `P`, `V`, `U`, ...);
* `ideal_gas`: `P * V = n * R * T` at every state;
* `internal_energy`: `U = n * C_V * T` at every state, with `C_V` constant;
* `reversible_adiabatic`: `dU/dt = -P * dV/dt` along the process, the
  differential form of `dU = -p dV` for a reversible adiabatic change;
* `T_diff`, `V_diff`: the temperature and volume are differentiable in the
  process parameter, which is the quasi-static idealization needed to integrate
  the differential relation.

There is no reaction, no composition change, and no temperature dependence of
`C_V`.  The structure does not assume entropy, heat, or any path-independent
potential beyond the fields listed here.

固定量理想气体的可逆准静态绝热过程。过程用实数参数化。字段即卡片前提：
`constants.R` 为摩尔气体常数 `R > 0`；`n > 0` 为固定物质的量；`C_V > 0` 为
恒定摩尔定容热容；`gamma = 1 + R/C_V` 为热容比；`state t` 是参数 `t` 处的
热力学状态，复用 kernel 的 `ThermoState`；`ideal_gas` 为 `P * V = n * R * T`；
`internal_energy` 为 `U = n * C_V * T`；`reversible_adiabatic` 为沿过程的
`dU/dt = -P * dV/dt`，即 `dU = -p dV` 的微分形式；`T_diff`、`V_diff` 表示
温度与体积对过程参数可微，这是积分微分关系所需的准静态理想化。模型不含
反应、组成变化或 `C_V` 的温度依赖，也不额外假设熵、热量或其它势函数。 -/
structure ReversibleAdiabaticIdealGas where
  constants : PhysicalConstants
  n : ℝ
  n_pos : 0 < n
  C_V : ℝ
  C_V_pos : 0 < C_V
  gamma : ℝ
  gamma_eq : gamma = 1 + constants.R / C_V
  state : ℝ → ThermoState
  ideal_gas : ∀ t, (state t).P * (state t).V = n * constants.R * (state t).T
  internal_energy : ∀ t, (state t).U = n * C_V * (state t).T
  reversible_adiabatic : ∀ t,
    deriv (fun s => (state s).U) t = - (state t).P * deriv (fun s => (state s).V) t
  T_diff : Differentiable ℝ fun t => (state t).T
  V_diff : Differentiable ℝ fun t => (state t).V

/-- Pressure along the process, reusing the pressure component of the kernel
thermodynamic state.

沿过程的压力，直接复用 kernel 热力学状态的 `P` 分量。 -/
def ReversibleAdiabaticIdealGas.pressure (M : ReversibleAdiabaticIdealGas)
    (t : ℝ) : ℝ :=
  (M.state t).P

/-- Temperature along the process.

沿过程的温度。 -/
def ReversibleAdiabaticIdealGas.temperature (M : ReversibleAdiabaticIdealGas)
    (t : ℝ) : ℝ :=
  (M.state t).T

/-- Volume along the process.

沿过程的体积。 -/
def ReversibleAdiabaticIdealGas.volume (M : ReversibleAdiabaticIdealGas)
    (t : ℝ) : ℝ :=
  (M.state t).V

/-! ### A concrete normalized witness

The following definitions build a small consistency witness.  They use the
normalized constants `R = 1`, `n = 1`, `C_V = 2` (hence `γ = 3/2`), not
physical SI values.  The witness is used only to show that the model is
inhabited and that the invariants have non-vacuous numerical content.

以下定义构造一个小型一致性见证，使用归一化常数 `R = 1`、`n = 1`、
`C_V = 2`（故 `γ = 3/2`），不是物理 SI 数值。该见证只用于说明模型非空，
以及不变量具有非平凡的数值内容。 -/

/-- Unit constants used only for the normalized witness (not physical SI values).

仅用于归一化见证的单位常数（不是物理 SI 数值）。 -/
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

/-- Witness temperature `T(t) = exp(-t/2)`.

见证温度 `T(t) = exp(-t/2)`。 -/
noncomputable def exampleT (t : ℝ) : ℝ := Real.exp (-(1/2) * t)

/-- Witness volume `V(t) = exp(t)`.

见证体积 `V(t) = exp(t)`。 -/
noncomputable def exampleV (t : ℝ) : ℝ := Real.exp t

/-- Witness pressure `p(t) = exp(-3t/2)`, so that `p V = T` for the normalized
choice `n = R = 1`.

见证压力 `p(t) = exp(-3t/2)`，于是归一化选择 `n = R = 1` 时 `p V = T`。 -/
noncomputable def exampleP (t : ℝ) : ℝ := Real.exp (-(3/2) * t)

/-- Witness internal energy `U(t) = 2 exp(-t/2)`, i.e. `n C_V T` with
`n = 1` and `C_V = 2`.

见证内能 `U(t) = 2 exp(-t/2)`，即 `n = 1`、`C_V = 2` 时的 `n C_V T`。 -/
noncomputable def exampleU (t : ℝ) : ℝ := 2 * Real.exp (-(1/2) * t)

/-- Isothermal comparison pressure at the same volume as the witness:
`p_iso(t) = n R T(0) / V(t) = exp(-t)` for the normalized constants.

与见证同体积的等温比较压力：在归一化常数下
`p_iso(t) = n R T(0) / V(t) = exp(-t)`。 -/
noncomputable def isothermalPressure (t : ℝ) : ℝ := Real.exp (-t)

theorem exampleT_pos (t : ℝ) : 0 < exampleT t := Real.exp_pos _

theorem exampleV_pos (t : ℝ) : 0 < exampleV t := Real.exp_pos _

theorem exampleP_pos (t : ℝ) : 0 < exampleP t := Real.exp_pos _

/-- The thermodynamic state of the normalized witness at parameter `t`.

归一化见证在参数 `t` 处的热力学状态。 -/
noncomputable def exampleState (t : ℝ) : ThermoState where
  T := exampleT t
  P := exampleP t
  V := exampleV t
  U := exampleU t
  H := exampleU t + exampleP t * exampleV t
  S := 0
  G := exampleU t + exampleP t * exampleV t
  A := exampleU t
  T_pos := exampleT_pos t
  P_pos := exampleP_pos t
  V_pos := exampleV_pos t

end ADIABAT
