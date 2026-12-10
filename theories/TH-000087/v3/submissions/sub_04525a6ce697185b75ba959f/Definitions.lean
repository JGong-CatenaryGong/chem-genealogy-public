/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Definitions module.

  The theory card states that, for two harmonic potential-energy surfaces with the
  same mass `m` and angular frequency `ω` whose equilibria are displaced by `Δq`,
  the vibrational overlap intensities out of the initial vibrational ground state
  are the Poisson weights

      P_v = |⟨v'|0⟩|² = e^{-S} S^v / v!,      v = 0, 1, 2, …

  with the Huang–Rhys factor `S = λ/(ħω) = m ω (Δq)²/(2ħ)`, `λ` the
  reorganization energy.  The card then asserts the sum rule `∑_v P_v = 1`,
  the mean `∑_v v P_v = S`, the variance `∑_v (v - S)² P_v = S`, and the
  generating function `∑_v P_v z^v = e^{S (z-1)}`.

  This module fixes the vocabulary of the artifact:

  * `FCPOIS.fcIntensity` — the Franck–Condon intensity `P_v` as a function of the
    dimensionless Huang–Rhys factor `S` and the final vibrational quantum number
    `v`.  The card *gives* this Poisson form; the overlap integral
    `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)` of two displaced equal-frequency harmonic
    oscillators is recorded as a `premise_gap` rather than re-derived here.
  * `FCPOIS.huangRhysFromGeometry` and `FCPOIS.huangRhysFromReorganization` —
    the two displayed definitions of `S` in the card.
  * `FCPOIS.reducedPlanck` — `ħ = h/(2π)` built on the shared kernel interface
    `ChemLean.Kernel.PhysicalConstants`.
  * `FCPOIS.DisplacedEqualFrequencyModel` — the displaced, equal-frequency,
    single-mode (no mode mixing, no Dushinsky rotation) model, carrying mass,
    frequency and displacement positivity as ordinary structure fields together
    with the projections and instantiation lemmas required by the discipline.
  * `FCPOIS.poissonSumRuleStatement`, … — nothing here; the assertions live in
    `Statements.lean`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，定义模块。

  卡片断言：两个质量 `m`、角频率 `ω` 相同而平衡位置相差 `Δq` 的谐振势能面，
  从初始振动基态出发的振动重叠强度是 Poisson 权重 `P_v = e^{-S} S^v / v!`，
  其中 Huang–Rhys 因子 `S = λ/(ħω) = m ω (Δq)²/(2ħ)`，`λ` 为重组能。
  卡片进一步给出求和定则 `∑_v P_v = 1`、均值 `∑_v v P_v = S`、
  方差 `∑_v (v - S)² P_v = S` 与生成函数 `∑_v P_v z^v = e^{S(z-1)}`。

  本模块固定工件所用的词汇：`FCPOIS.fcIntensity`（作为 `S` 与 `v` 的函数的
  Franck–Condon 强度）、`FCPOIS.huangRhysFromGeometry` 与
  `FCPOIS.huangRhysFromReorganization`（卡片显示的两个 `S` 定义）、
  `FCPOIS.reducedPlanck`（基于共享 kernel 接口
  `ChemLean.Kernel.PhysicalConstants` 的 `ħ = h/(2π)`），以及
  `FCPOIS.DisplacedEqualFrequencyModel`（等频、单模、纯位移的模型，质量、
  频率与位移的正性作为普通结构字段，并配以纪律要求的投影与实例化定理）。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FCPOIS

open scoped BigOperators
open ChemLean.Kernel

noncomputable section

/-! ### The Poisson form of the Franck–Condon intensities -/

/-- Franck–Condon intensity `P_v = e^{-S} S^v / v!` out of the initial vibrational
    ground state, as a function of the dimensionless Huang–Rhys factor `S` and the
    final vibrational quantum number `v`.  `P_v` is the squared vibrational overlap
    `|⟨v'|0⟩|²`. -/
def fcIntensity (S : ℝ) (v : ℕ) : ℝ :=
  Real.exp (-S) * (S ^ v / (v.factorial : ℝ))

/-- The card's first display of the Huang–Rhys factor:
    `S = m ω (Δq)² / (2 ħ)`, with `m` the (common) mass, `ω` the (common) angular
    frequency, `Δq` the equilibrium displacement and `ħ` the reduced Planck
    constant. -/
def huangRhysFromGeometry (m ω Δq hbar : ℝ) : ℝ :=
  m * ω * Δq ^ 2 / (2 * hbar)

/-- The card's second display of the Huang–Rhys factor: `S = λ / (ħ ω)`, with `λ`
    the reorganization energy. -/
def huangRhysFromReorganization (lambda hbarOmega : ℝ) : ℝ :=
  lambda / hbarOmega

/-- Reduced Planck constant `ħ = h / (2π)` built on the shared kernel interface
    `ChemLean.Kernel.PhysicalConstants`, whose field `h` is the Planck constant. -/
def reducedPlanck (C : PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

theorem reducedPlanck_pos (C : PhysicalConstants) : 0 < reducedPlanck C := by
  unfold reducedPlanck
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  exact div_pos C.h_pos hp

theorem reducedPlanck_ne_zero (C : PhysicalConstants) : reducedPlanck C ≠ 0 :=
  ne_of_gt (reducedPlanck_pos C)

/-! ### The displaced, equal-frequency harmonic model -/

/-- Displaced, equal-frequency harmonic vibronic model.

    Both potential-energy surfaces share the mass `m` and the angular frequency `ω`
    (equal frequencies, no mode mixing, no Dushinsky rotation); only the equilibrium
    position is displaced by `Δq`.  The card's model class is exactly
    "displaced equal-frequency harmonic vibronic model", so the structure carries
    the mass and frequency positivity as ordinary fields.  The Planck constant is
    taken from the shared kernel interface `ChemLean.Kernel.PhysicalConstants`.

    等频、纯位移的谐振振动电子模型：两个势能面共享质量 `m` 与角频率 `ω`
    （等频、无模式混合、无 Dushinsky 转动），仅平衡位置相差 `Δq`。
    质量与频率的正性作为普通结构字段；Planck 常数取自共享 kernel 接口
    `ChemLean.Kernel.PhysicalConstants`。 -/
structure DisplacedEqualFrequencyModel where
  /-- Shared kernel physical constants (in particular the Planck constant). -/
  consts : PhysicalConstants
  /-- Common mass `m` of the two surfaces. -/
  m : ℝ
  /-- Common angular frequency `ω` of the two surfaces. -/
  ω : ℝ
  /-- Displacement `Δq` between the two equilibrium positions. -/
  Δq : ℝ
  mass_pos : 0 < m
  omega_pos : 0 < ω

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- Reduced Planck constant `ħ = h/(2π)` of the model, inherited from the kernel
    physical constants. -/
def hbar : ℝ := reducedPlanck M.consts

theorem hbar_pos : 0 < M.hbar := reducedPlanck_pos M.consts

theorem hbar_ne_zero : M.hbar ≠ 0 := ne_of_gt M.hbar_pos

/-- Dimensionless displacement (Huang–Rhys factor) `S = m ω (Δq)²/(2ħ)`. -/
def S : ℝ := M.m * M.ω * M.Δq ^ 2 / (2 * M.hbar)

/-- `S` is the card's geometric display `huangRhysFromGeometry`. -/
theorem S_eq_geometry : M.S = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := rfl

/-- Reorganization energy of the displaced oscillator, `λ = m ω² (Δq)² / 2`. -/
def reorganizationEnergy : ℝ := M.m * M.ω ^ 2 * M.Δq ^ 2 / 2

/-- The card's equality `S = λ/(ħω) = m ω (Δq)²/(2ħ)`: with the reorganization
    energy `λ = m ω² (Δq)²/2` the two displayed formulas for `S` agree. -/
theorem S_eq_lambda_div : M.S = M.reorganizationEnergy / (M.hbar * M.ω) := by
  unfold S reorganizationEnergy
  have hm : M.hbar ≠ 0 := M.hbar_ne_zero
  have hw : M.ω ≠ 0 := ne_of_gt M.omega_pos
  field_simp

/-- The reorganization energy is nonnegative. -/
theorem reorganizationEnergy_nonneg : 0 ≤ M.reorganizationEnergy := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  unfold reorganizationEnergy
  positivity

/-- The Huang–Rhys factor is nonnegative; it is the mean vibrational excitation
    of the Poisson distribution proved in `Statements.lean`. -/
theorem S_nonneg : 0 ≤ M.S := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  have hh : 0 < M.hbar := M.hbar_pos
  unfold S
  positivity

/-- With no displacement the Huang–Rhys factor vanishes. -/
theorem S_eq_zero_iff : M.S = 0 ↔ M.Δq = 0 := by
  have hS : M.S = (M.m * M.ω / (2 * M.hbar)) * M.Δq ^ 2 := by
    unfold S
    ring
  have hc : M.m * M.ω / (2 * M.hbar) ≠ 0 := by
    have hm : 0 < M.m := M.mass_pos
    have hw : 0 < M.ω := M.omega_pos
    have hh : 0 < M.hbar := M.hbar_pos
    have : 0 < M.m * M.ω / (2 * M.hbar) := by positivity
    exact ne_of_gt this
  rw [hS]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hc
    · have h2 : M.Δq * M.Δq = 0 := by simpa [pow_two] using h
      exact (mul_eq_zero.mp h2).elim id id
  · intro h
    rw [h]
    ring

/-- The Franck–Condon intensity of the model, `P_v = e^{-S} S^v / v!` with the
    Huang–Rhys factor `S` of the model. -/
def intensity (v : ℕ) : ℝ := fcIntensity M.S v

/-- The model's intensity is the Poisson weight of its Huang–Rhys factor. -/
theorem intensity_eq (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

end DisplacedEqualFrequencyModel

end

end FCPOIS
