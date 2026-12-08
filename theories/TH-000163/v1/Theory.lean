/-
  ADIABAT — root module for TH-000163, reversible adiabatic relations for
  ideal gases.

  Model / 模型:
  A differentiable quasi-static process of a fixed amount `n` of ideal gas.
  The kernel `ThermoState` supplies `T`, `P`, `V`, and `U`; the public fields of
  `ReversibleAdiabaticIdealGas` state the ideal-gas law `p V = n R T`, the
  internal energy `U = n C_V T` with constant molar `C_V`, the heat-capacity
  ratio `γ = 1 + R/C_V`, and the reversible adiabatic differential relation
  `dU = -p dV`.  No reaction, composition change, irreversibility, or nonideal
  equation of state is included.

  固定量 `n` 理想气体的可微准静态过程。kernel `ThermoState` 提供 `T`、`P`、
  `V`、`U`；`ReversibleAdiabaticIdealGas` 的公开字段给出理想气体状态方程
  `p V = n R T`、恒定摩尔 `C_V` 下的内能 `U = n C_V T`、热容比
  `γ = 1 + R/C_V`，以及可逆绝热微分关系 `dU = -p dV`。模型不包含反应、
  组成变化、不可逆性或非理想状态方程。

  Established / 已建立:
  * `ADIABAT.adiabatic_invariants`: the three equivalent products
    `T V^(γ-1)`, `p V^γ`, `T^γ p^(1-γ)` are invariant, and
    `T₂/T₁ = (V₁/V₂)^(γ-1)`.
  * `ADIABAT.adiabatic_temperature_volume_invariant`,
    `ADIABAT.adiabatic_pressure_volume_invariant`,
    `ADIABAT.adiabatic_temperature_pressure_invariant`: the individual
    invariant forms.
  * `ADIABAT.adiabatic_cools_on_expansion` and
    `ADIABAT.adiabatic_pressure_below_isothermal`: for `γ > 1`, expansion
    cools the gas and gives a pressure strictly below the isothermal pressure
    at the same volume.
  * `ADIABAT.normalized_witness_nontrivial` and
    `ADIABAT.normalized_witness_isothermal_contrast`: a normalized concrete
    witness with `R = 1`, `n = 1`, `C_V = 2`, `γ = 3/2`, `T = exp(-t/2)`,
    `V = exp(t)`, showing that the model is inhabited and the invariants are
    numerically non-vacuous.

  已建立：三种等价乘积 `T V^(γ-1)`、`p V^γ`、`T^γ p^(1-γ)` 不变，且
  `T₂/T₁ = (V₁/V₂)^(γ-1)`；各个乘积形式分别陈述；当 `γ > 1` 时膨胀降温，
  且同体积下绝热压力严格低于等温压力；归一化具体见证（`R = 1`、`n = 1`、
  `C_V = 2`、`γ = 3/2`、`T = exp(-t/2)`、`V = exp(t)`）说明模型非空且
  不变量具有非平凡数值内容。

  Not claimed / 未声称:
  * no relation for irreversible adiabatic expansion;
  * no nonideal equation of state;
  * no temperature-dependent `C_V`;
  * no numerical SI calibration of the normalized witness;
  * no claim about entropy, heat, or the second law beyond the explicit fields.

  未声称：不可逆绝热膨胀的关系、非理想状态方程、`C_V` 的温度依赖、归一化
  见证的数值 SI 标定，以及显式字段之外的熵、热量或第二定律结论。

  The artifact contains no proof placeholders, no project-defined axioms, no
  evaluator-based decision procedure, and no non-standard compiler extensions.
  Toolchain:
  leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
