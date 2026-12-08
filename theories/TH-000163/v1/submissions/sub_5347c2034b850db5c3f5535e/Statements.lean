/-
  ADIABAT — main statements for reversible adiabatic relations of ideal gases.

  The primary theorem `ADIABAT.adiabatic_invariants` bundles the card's four
  equivalent finite relations for every reversible, quasi-static, adiabatic
  process of a fixed amount of ideal gas with constant `C_V`:

  * `T V^(γ-1) = constant`;
  * `p V^γ = constant`;
  * `T^γ p^(1-γ) = constant`;
  * `T₂/T₁ = (V₁/V₂)^(γ-1)`.

  The remaining main statements expose the individual products, the adiabatic
  cooling on expansion (contrast with isothermal behavior), and the normalized
  witness that shows the assumptions are jointly satisfiable and the
  invariants are numerically non-vacuous.

  本文件给出理想气体可逆绝热关系的主要陈述。主定理
  `ADIABAT.adiabatic_invariants` 将卡片的四个等价有限关系组合起来，适用于
  固定量、`C_V` 恒定的理想气体的每个可逆准静态绝热过程：
  `T V^(γ-1) = 常数`、`p V^γ = 常数`、`T^γ p^(1-γ) = 常数`、
  `T₂/T₁ = (V₁/V₂)^(γ-1)`。其余主要陈述分别给出各个乘积、膨胀降温
  （与等温行为的对比），以及说明假设可同时满足、不变量具有非平凡数值内容
  的归一化见证。
-/
import Proofs

namespace ADIABAT

open ChemLean.Kernel

/-- **Primary result**: along every reversible quasi-static adiabatic process
of a fixed amount of ideal gas with constant `C_V`, the products
`T V^(γ-1)`, `p V^γ`, `T^γ p^(1-γ)` are all invariant between any two
parameter values, and the finite ratio `T₂/T₁ = (V₁/V₂)^(γ-1)` holds.

The theorem is explicitly conditional on the model fields: ideal-gas law,
`U = n C_V T` with constant `C_V`, `γ = 1 + R/C_V`, differentiability, and the
reversible adiabatic differential relation `dU = -p dV`.

**主结果**：对固定量、`C_V` 恒定的理想气体的每个可逆准静态绝热过程，
`T V^(γ-1)`、`p V^γ`、`T^γ p^(1-γ)` 在任意两个参数值之间都不变，且有限
比值 `T₂/T₁ = (V₁/V₂)^(γ-1)` 成立。定理显式地以模型字段为条件：理想气体
状态方程、`U = n C_V T`（`C_V` 恒定）、`γ = 1 + R/C_V`、可微性以及可逆
绝热微分关系 `dU = -p dV`。 -/
theorem adiabatic_invariants (M : ReversibleAdiabaticIdealGas) (t₀ t : ℝ) :
    (M.state t).T * (M.state t).V ^ (M.gamma - 1) =
        (M.state t₀).T * (M.state t₀).V ^ (M.gamma - 1) ∧
    (M.state t).P * (M.state t).V ^ M.gamma =
        (M.state t₀).P * (M.state t₀).V ^ M.gamma ∧
    (M.state t).T ^ M.gamma * (M.state t).P ^ (1 - M.gamma) =
        (M.state t₀).T ^ M.gamma * (M.state t₀).P ^ (1 - M.gamma) ∧
    (M.state t).T / (M.state t₀).T =
        ((M.state t₀).V / (M.state t).V) ^ (M.gamma - 1) :=
  ⟨M.TV_gamma_invariant t₀ t, M.pV_gamma_invariant t₀ t,
    M.Tp_invariant t₀ t, M.temperature_ratio t₀ t⟩

/-- The first card product, exposed separately: `T V^(γ-1)` is invariant.

卡片的第一种乘积（单独陈述）：`T V^(γ-1)` 不变。 -/
theorem adiabatic_temperature_volume_invariant (M : ReversibleAdiabaticIdealGas)
    (t₀ t : ℝ) :
    (M.state t).T * (M.state t).V ^ (M.gamma - 1) =
      (M.state t₀).T * (M.state t₀).V ^ (M.gamma - 1) :=
  M.TV_gamma_invariant t₀ t

/-- The second card product, exposed separately: `p V^γ` is invariant.

卡片的第二种乘积（单独陈述）：`p V^γ` 不变。 -/
theorem adiabatic_pressure_volume_invariant (M : ReversibleAdiabaticIdealGas)
    (t₀ t : ℝ) :
    (M.state t).P * (M.state t).V ^ M.gamma =
      (M.state t₀).P * (M.state t₀).V ^ M.gamma :=
  M.pV_gamma_invariant t₀ t

/-- The third card product, exposed separately: `T^γ p^(1-γ)` is invariant.

卡片的第三种乘积（单独陈述）：`T^γ p^(1-γ)` 不变。 -/
theorem adiabatic_temperature_pressure_invariant (M : ReversibleAdiabaticIdealGas)
    (t₀ t : ℝ) :
    (M.state t).T ^ M.gamma * (M.state t).P ^ (1 - M.gamma) =
      (M.state t₀).T ^ M.gamma * (M.state t₀).P ^ (1 - M.gamma) :=
  M.Tp_invariant t₀ t

/-- The card's finite ratio form `T₂/T₁ = (V₁/V₂)^(γ-1)`.

卡片的有限比值形式 `T₂/T₁ = (V₁/V₂)^(γ-1)`。 -/
theorem adiabatic_temperature_ratio (M : ReversibleAdiabaticIdealGas)
    (t₀ t : ℝ) :
    (M.state t).T / (M.state t₀).T =
      ((M.state t₀).V / (M.state t).V) ^ (M.gamma - 1) :=
  M.temperature_ratio t₀ t

/-- Adiabatic expansion with `γ > 1` cools the gas: `T(t) < T(t₀)`.  This is
the formal counterpart of the card's distinction between adiabatic and
isothermal behavior.

`γ > 1` 时的绝热膨胀使气体降温：`T(t) < T(t₀)`。这是卡片关于绝热与等温
行为区别的形式对应。 -/
theorem adiabatic_cools_on_expansion (M : ReversibleAdiabaticIdealGas)
    (hγ : 1 < M.gamma) {t₀ t : ℝ}
    (hV : (M.state t₀).V < (M.state t).V) :
    (M.state t).T < (M.state t₀).T :=
  M.cooling_on_expansion hγ hV

/-- At the same expanded volume, the adiabatic pressure is strictly below the
isothermal ideal-gas pressure `n R T(t₀) / V(t)` when `γ > 1`.

当 `γ > 1` 时，在相同膨胀后体积处，绝热压力严格低于等温理想气体压力
`n R T(t₀) / V(t)`。 -/
theorem adiabatic_pressure_below_isothermal (M : ReversibleAdiabaticIdealGas)
    (hγ : 1 < M.gamma) {t₀ t : ℝ}
    (hV : (M.state t₀).V < (M.state t).V) :
    (M.state t).P < M.n * M.constants.R * (M.state t₀).T / (M.state t).V :=
  M.adiabatic_pressure_lt_isothermal hγ hV

/-- The normalized witness exhibits a genuine expansion: `T` and `V` both change
between `t = 0` and `t = 1`, while `T V^(γ-1)` remains `1` at both endpoints.

归一化见证展示真实的膨胀：在 `t = 0` 与 `t = 1` 之间 `T` 与 `V` 都改变，
而 `T V^(γ-1)` 在两个端点都保持为 `1`。 -/
theorem normalized_witness_nontrivial :
    (exampleModel.state 1).T ≠ (exampleModel.state 0).T ∧
    (exampleModel.state 1).V ≠ (exampleModel.state 0).V ∧
    (exampleModel.state 1).T * (exampleModel.state 1).V ^ (exampleModel.gamma - 1) =
      (exampleModel.state 0).T * (exampleModel.state 0).V ^ (exampleModel.gamma - 1) :=
  ⟨example_T_ne, example_V_ne, by rw [example_product_one, example_product_zero]⟩

/-- The normalized witness also exhibits the adiabatic/isothermal pressure
contrast at the same expanded volume.

归一化见证还在相同膨胀后体积处展示绝热/等温压力对比。 -/
theorem normalized_witness_isothermal_contrast :
    (exampleModel.state 1).P < isothermalPressure 1 :=
  example_adiabatic_below_isothermal

end ADIABAT
