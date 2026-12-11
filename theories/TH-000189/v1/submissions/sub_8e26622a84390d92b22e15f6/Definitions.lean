/-
ChemLean theory TH-000189 — Schulz–Zimm chain-length distribution and dispersity.

This file collects the *definitions* used by the formalization.  The mathematical
statements live in `Statements.lean`, their proofs in `Proofs.lean`, and
`Theory.lean` is the entry file.

Conventions (number-fraction convention, 数量分数约定):
* `k > 0` is the (dimensionless) shape parameter.
* `x = M / M_n > 0` is the relative chain length / relative molar mass.
* `f_k x = k ^ k * x ^ (k - 1) * exp (-(k * x)) / Gamma k` is the number-fraction
  density; it is a function on all of `ℝ`, but all integrals are taken over `Ioi 0`.
* `w_k x = x * f_k x` is the corresponding mass-fraction (weight-fraction) density.
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace ChemLean.SZD

open MeasureTheory
open ChemLean.Kernel

/-! ## Dimensional interface (reusing `ChemLean.Kernel.Dimensions`) -/

/-- 摩尔质量的量纲 `M N⁻¹`（即 `kg mol⁻¹`）。
    Molar-mass dimension `M N⁻¹`, i.e. `kg mol⁻¹`. -/
def molarMassDim : Dimension := Dimension.mass - Dimension.amount

/-- 摩尔质量量纲的分量展开。
    Component expansion of the molar-mass dimension. -/
theorem molarMassDim_eq : molarMassDim = ({ M := 1, N := -1 } : Dimension) := by
  ext <;> decide

/-- 两个摩尔质量之比是无量纲量：`(M N⁻¹) − (M N⁻¹) = 0`。
    A ratio of two molar masses is dimensionless. -/
theorem molarMassDim_sub_self : molarMassDim - molarMassDim = Dimension.dimensionless := by
  ext <;> decide

/-- 相对链长 `X = M / M_n`：两个摩尔质量之比，故为无量纲量。
    Relative chain length `X = M / M_n`, a dimensionless ratio of molar masses. -/
noncomputable def relativeChainLength (M Mn : Quantity molarMassDim) :
    Quantity Dimension.dimensionless :=
  ⟨M.val / Mn.val⟩

/-! ## Densities and moments -/

/-- 数量分数 Schulz–Zimm 密度 `f_k(x) = k^k x^{k-1} e^{-kx} / Γ(k)`。
    定义在全体实数上；只有 `x > 0` 上的取值有概率意义。
    Number-fraction Schulz–Zimm density `f_k(x) = k^k x^{k-1} e^{-kx} / Γ(k)`.
    Defined on all of `ℝ`; only its values on `x > 0` are probabilistically meaningful. -/
noncomputable def numberDensity (k x : ℝ) : ℝ :=
  k ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(k * x))

/-- 质量分数（重均）密度 `w_k(x) = x f_k(x)`。
    Mass-fraction (weight-fraction) density `w_k(x) = x f_k(x)`. -/
noncomputable def massDensity (k x : ℝ) : ℝ :=
  x * numberDensity k x

/-- 数量分数密度下的 `r` 阶矩 `E[X^r] = ∫_0^∞ x^r f_k(x) dx`；
    当 `r ≤ -k` 时该积分发散，此时该定义取 Lean 的零值，不承载数学含义。
    The `r`-th moment `E[X^r] = ∫_0^∞ x^r f_k(x) dx` under the number-fraction density;
    the integral diverges for `r ≤ -k`, where Lean's junk value carries no meaning. -/
noncomputable def moment (k r : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x ^ r * numberDensity k x

/-- 方差 `Var(X) = E[X²] − E[X]²`。
    Variance `Var(X) = E[X²] − E[X]²`. -/
noncomputable def variance (k : ℝ) : ℝ :=
  moment k 2 - (moment k 1) ^ 2

/-- 由矩比给出的分散度 `D = E[X²] / E[X]²`。
    Dispersity as a ratio of moments, `D = E[X²] / E[X]²`. -/
noncomputable def dispersityOfMoments (k : ℝ) : ℝ :=
  moment k 2 / (moment k 1) ^ 2

/-- 重均摩尔质量 `M_w = M_n · E[X²]/E[X]`。
    Weight-average molar mass `M_w = M_n · E[X²]/E[X]`. -/
noncomputable def weightAverageMass (Mn k : ℝ) : ℝ :=
  Mn * (moment k 2 / moment k 1)

/-- 分散度 `D = M_w / M_n`。
    Dispersity `D = M_w / M_n`. -/
noncomputable def dispersity (Mn k : ℝ) : ℝ :=
  weightAverageMass Mn k / Mn

end ChemLean.SZD
