/-
  Theory TH-000120 — RAOULT
  Proofs/RaoultLaw.lean — Raoult 定律的推导 / derivation of Raoult's law

  【中文】卡片："若蒸气理想，化学平衡给出 $p_i = x_i p_i^*$"。本模块把该推导形式化：
  * 理想溶液：`μ_i = μ_i^* + R T ln x_i`；
  * 理想蒸气：`ν_i = ν_i^* + R T ln (p_i / p_i^*)`（`ν_i^*` 为纯蒸气在 `p_i^*` 处的化学势）；
  * 纯组元参考匹配：`ν_i^* = μ_i^*`；
  * 化学平衡：`μ_i = ν_i`。
  两式相减并利用 `R T ≠ 0` 得到 `ln x_i = ln (p_i / p_i^*)`，再由
  `Real.log_injOn_pos`（`ln` 在正数上单射）得到 `x_i = p_i / p_i^*`，即 `p_i = x_i p_i^*`。

  [English] Card: "If the vapor is ideal, chemical equilibrium gives $p_i = x_i p_i^*$".
  This module formalizes the derivation:
  * ideal solution: `μ_i = μ_i^* + R T ln x_i`;
  * ideal vapor: `ν_i = ν_i^* + R T ln (p_i / p_i^*)` (`ν_i^*` is the pure-vapor chemical
    potential at `p_i^*`);
  * pure-component reference matching: `ν_i^* = μ_i^*`;
  * chemical equilibrium: `μ_i = ν_i`.
  Subtracting and using `R T ≠ 0` gives `ln x_i = ln (p_i / p_i^*)`; injectivity of `ln` on
  positive reals (`Real.log_injOn_pos`) gives `x_i = p_i / p_i^*`, i.e. `p_i = x_i p_i^*`.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Raoult

open Filter

/-- 【中文】Raoult 定律的显式形式（结构无关）：在理想溶液化学势律、理想蒸气化学势律、
纯组元参考匹配、化学平衡与正性假设下，`p_i = x_i p_i^*`。
    [English] Structure-free explicit form of Raoult's law: under the ideal-solution
    chemical-potential law, the ideal-vapor chemical-potential law, pure-component reference
    matching, chemical equilibrium and positivity, `p_i = x_i p_i^*`. -/
theorem raoultLaw_explicit {ι : Type*} (x muStar nu nuStar p pStar : ι → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T)
    (hx : ∀ i, 0 < x i)
    (hp : ∀ i, 0 < p i) (hpStar : ∀ i, 0 < pStar i)
    (hVapor : ∀ i, nu i = nuStar i + R * T * Real.log (p i / pStar i))
    (hPure : ∀ i, nuStar i = muStar i)
    (hEq : ∀ i, muStar i + R * T * Real.log (x i) = nu i) (i : ι) :
    p i = x i * pStar i := by
  have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
  -- The three laws at component `i` give `R T ln x_i = R T ln (p_i / p_i^*)`.
  have hlogeq : Real.log (x i) = Real.log (p i / pStar i) := by
    have h1 : muStar i + R * T * Real.log (x i)
        = muStar i + R * T * Real.log (p i / pStar i) := by
      calc muStar i + R * T * Real.log (x i) = nu i := hEq i
        _ = nuStar i + R * T * Real.log (p i / pStar i) := hVapor i
        _ = muStar i + R * T * Real.log (p i / pStar i) := by rw [hPure i]
    have h2 : R * T * Real.log (x i) = R * T * Real.log (p i / pStar i) := by
      linarith
    exact mul_left_cancel₀ hRT h2
  have hxpos : 0 < x i := hx i
  have hrpos : 0 < p i / pStar i := div_pos (hp i) (hpStar i)
  -- Injectivity of `ln` on positive reals.
  have hxeq : x i = p i / pStar i :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr hrpos) hlogeq
  rw [hxeq]
  exact (div_mul_cancel₀ (p i) (ne_of_gt (hpStar i))).symm

/-- 【中文】化学势 `x ↦ μ_i^* + R T ln x` 在 `x > 0` 上严格递增（对数组分的对数依赖）。
    [English] The chemical potential `x ↦ μ_i^* + R T ln x` is strictly increasing on
    `x > 0` (the logarithmic composition dependence). -/
theorem idealChemicalPotential_strictMonoOn {ι : Type*} (muStar : ι → ℝ) (R T : ℝ) (i : ι)
    (hR : 0 < R) (hT : 0 < T) :
    StrictMonoOn (fun x : ℝ => muStar i + R * T * Real.log x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlog : Real.log x < Real.log y := Real.log_lt_log hx hxy
  have hRT : 0 < R * T := mul_pos hR hT
  nlinarith

/-- 【中文】当 `x → 0⁺` 时化学势趋于 `-∞`（卡片"全摩尔分数范围"的对数依赖；在 `x = 0`
处 Lean 的 `Real.log 0 = 0` 只给出形式上的约定值，因此用极限陈述物理行为）。
    [English] As `x → 0⁺` the chemical potential tends to `-∞` (the logarithmic dependence
    over the full mole-fraction range; at `x = 0` Lean's `Real.log 0 = 0` gives only the
    formal convention value, so the physical behavior is stated as a limit). -/
theorem idealChemicalPotential_tendsto_atBot {ι : Type*} (muStar : ι → ℝ) (R T : ℝ) (i : ι)
    (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun x : ℝ => muStar i + R * T * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hmul : Tendsto (fun x : ℝ => R * T * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    Filter.Tendsto.const_mul_atBot (mul_pos hR hT) Real.tendsto_log_nhdsGT_zero
  rw [Filter.tendsto_atBot] at hmul ⊢
  intro b
  filter_upwards [hmul (b - muStar i)] with x hx
  linarith

/-- 【中文】在 `0 < x ≤ 1` 上化学势不超过纯组元值：`μ_i^* + R T ln x ≤ μ_i^*`。
    [English] On `0 < x ≤ 1` the chemical potential does not exceed the pure-component
    value: `μ_i^* + R T ln x ≤ μ_i^*`. -/
theorem idealChemicalPotential_le_muStar {ι : Type*} (muStar : ι → ℝ) (R T : ℝ) (i : ι)
    (hR : 0 < R) (hT : 0 < T) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    muStar i + R * T * Real.log x ≤ muStar i := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hRT : 0 < R * T := mul_pos hR hT
  nlinarith

end Raoult
