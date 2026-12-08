/-
  TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  Definitions module.

  This module fixes the mathematical objects used by the theory card.  Reaction
  stoichiometry is not redefined: the coefficient function is the shared kernel
  field `ChemLean.Kernel.ReactionStoichiometry.coeff`, whose convention is
  "reactants negative, products positive".

  * `reactionHeatCapacity σ Cp T = ∑ i, σ.coeff i * Cp i T` is the card's
    `ΔrCp° = ∑_i ν_i Cp_i°`;
  * `reactionEnthalpy σ H T = ∑ i, σ.coeff i * H i T` and
    `reactionEntropy σ S T = ∑ i, σ.coeff i * S i T` are the standard
    products-minus-reactants reaction properties;
  * `transitionEnthalpy` and `transitionEntropy` add one explicit first-order
    phase-transition step to a smooth baseline, reusing the shared kernel type
    `ChemLean.Kernel.PhaseTransition`;
  * `SpeciesData` bundles species-level standard-state data together with the
    explicit per-species temperature-derivative laws.

  理论卡 TH-000118 —— 反应焓与反应熵的 Kirchhoff 温度定律，定义模块。

  本模块固定理论卡使用的数学对象。化学计量关系不重新定义：系数函数直接使用
  共享 kernel 字段 `ChemLean.Kernel.ReactionStoichiometry.coeff`，其约定为
  “反应物为负、产物为正”。

  * `reactionHeatCapacity σ Cp T = ∑ i, σ.coeff i * Cp i T` 即卡片的
    `ΔrCp° = ∑_i ν_i Cp_i°`；
  * `reactionEnthalpy σ H T = ∑ i, σ.coeff i * H i T` 与
    `reactionEntropy σ S T = ∑ i, σ.coeff i * S i T` 是标准的“产物减反应物”
    反应性质；
  * `transitionEnthalpy` 与 `transitionEntropy` 在光滑基线上显式加入一个
    一级相变台阶，并复用共享 kernel 类型 `ChemLean.Kernel.PhaseTransition`；
  * `SpeciesData` 打包物种级标准态数据与显式的逐物种温度导数定律。
-/
import ChemLean.Kernel.Thermo
import ChemLean.Kernel.Stoichiometry
import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false

namespace Kirchhoff

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Standard reaction heat capacity at constant pressure:
    `ΔrCp°(T) = ∑ i, ν_i * Cp_i°(T)`, with `ν` the kernel stoichiometry. -/
noncomputable def reactionHeatCapacity
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ i, σ.coeff i * Cp i T

/-- Standard reaction enthalpy, products minus reactants:
    `ΔrH°(T) = ∑ i, ν_i * H_i°(T)`, with `ν` the kernel stoichiometry. -/
noncomputable def reactionEnthalpy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (H : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ i, σ.coeff i * H i T

/-- Standard reaction entropy, products minus reactants:
    `ΔrS°(T) = ∑ i, ν_i * S_i°(T)`, with `ν` the kernel stoichiometry. -/
noncomputable def reactionEntropy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (S : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ i, σ.coeff i * S i T

/-- Standard reaction enthalpy with one explicit first-order phase transition at
    `tr.Ttr`: a smooth baseline `H₀` plus the transition enthalpy `tr.deltaH`
    applied for `T ≥ tr.Ttr`. -/
noncomputable def transitionEnthalpy (H₀ : ℝ → ℝ) (tr : ChemLean.Kernel.PhaseTransition)
    (T : ℝ) : ℝ :=
  H₀ T + if tr.Ttr ≤ T then tr.deltaH else 0

/-- Standard reaction entropy with one explicit first-order phase transition at
    `tr.Ttr`: a smooth baseline `S₀` plus the transition entropy `tr.deltaS`
    applied for `T ≥ tr.Ttr`. -/
noncomputable def transitionEntropy (S₀ : ℝ → ℝ) (tr : ChemLean.Kernel.PhaseTransition)
    (T : ℝ) : ℝ :=
  S₀ T + if tr.Ttr ≤ T then tr.deltaS else 0

/-- Symbol, unit and reference-state convention of the reaction properties. -/
def kirchhoffConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ΔrH°, ΔrS°, ΔrCp°"
    unit := "J/mol, J/(mol·K), J/(mol·K)"
    reference := "fixed pressure; one fixed standard-state convention" }

/-- Symbol, unit and reference-state convention of the absolute temperature. -/
def kirchhoffTemperatureConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "T, T₁, T₂, Ttr"
    unit := "K"
    reference := "absolute thermodynamic temperature, T > 0" }

/-- Bundled species-level standard-state data.

    The stoichiometry is the shared kernel `ReactionStoichiometry` record.  The
    fields `H_deriv` and `S_deriv` are the per-species temperature-derivative
    laws at fixed pressure, `(∂H_i/∂T)_p = Cp_i` and
    `(∂S_i/∂T)_p = Cp_i / T`, stated for `T > 0`.  They are ordinary structure
    fields, so they are exported as projections and can be unpacked into the
    explicit hypotheses of the main theorems. -/
structure SpeciesData (ι : Type*) [Fintype ι] where
  stoich : ChemLean.Kernel.ReactionStoichiometry ι
  Cp : ι → ℝ → ℝ
  H : ι → ℝ → ℝ
  S : ι → ℝ → ℝ
  H_deriv : ∀ T, 0 < T → ∀ i, HasDerivAt (H i) (Cp i T) T
  S_deriv : ∀ T, 0 < T → ∀ i, HasDerivAt (S i) (Cp i T / T) T

end Kirchhoff
