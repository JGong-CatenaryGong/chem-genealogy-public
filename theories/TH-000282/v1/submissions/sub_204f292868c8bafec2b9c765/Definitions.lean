import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for the Gouy–Chapman nonlinear surface-charge–potential relation (TH-000282)

This module defines the nonlinear Poisson–Boltzmann right-hand side, the first-integral
right-hand side, the surface charge density `σ_s = -ε ψ'(0)` (Grahame sign convention),
the Grahame right-hand side, the conserved first-integral energy, and the equilibrium
Boltzmann ion number densities of a symmetric `z:z` electrolyte.  The shared kernel
structure `ChemLean.Kernel.QuantityConvention` records the SI unit and reference
conventions, and `ChemLean.Kernel.PhysicalConstants` supplies `e` and `k_B` in the
bundled model structure `GOUYCHAP.GouyChapmanModel`.

中文摘要：本模块定义对称 `z:z` 电解质的非线性 Poisson–Boltzmann 方程右端、首积分右端、
按 Gouy–Chapman/Grahame 符号约定给出的表面电荷密度 `σ_s = -ε ψ'(0)`、Grahame 关系右端、
首积分守恒能量函数，以及平衡 Boltzmann 离子数密度与扩散层空间电荷密度。单位与参考态
约定复用共享 kernel 的 `QuantityConvention`，打包模型 `GouyChapmanModel` 中的元电荷 `e`
与 Boltzmann 常数 `k_B` 复用 kernel 的 `PhysicalConstants`。
-/

namespace GOUYCHAP

open ChemLean.Kernel

noncomputable section

/-- SI unit, reference potential, and surface-charge sign convention of the model. -/
def siUnitsConvention : QuantityConvention where
  symbol := "ψ, σ_s"
  unit := "V, C m^-2"
  reference := "bulk reference ψ(∞) = 0; σ_s = -ε ψ'(0) balances the diffuse layer"

/-- Right-hand side of the nonlinear Poisson–Boltzmann equation:
`ψ''(x) = (2 z e n_b / ε) sinh(z e ψ(x) / (k_B T))` (units `V m^-2`). -/
def poissonBoltzmannRHS (z e n_b ε T kB : ℝ) (ψ : ℝ) : ℝ :=
  (2 * z * e * n_b / ε) * Real.sinh (z * e * ψ / (kB * T))

/-- Right-hand side of the first integral:
`(ψ'(x))^2 = (8 n_b k_B T / ε) sinh^2(z e ψ(x) / (2 k_B T))` (units `V^2 m^-2`). -/
def firstIntegralRHS (z e n_b ε T kB : ℝ) (ψ : ℝ) : ℝ :=
  (8 * n_b * kB * T / ε) * (Real.sinh (z * e * ψ / (2 * kB * T))) ^ 2

/-- Surface charge density with the card's sign convention `σ_s = -ε ψ'(0)` (units `C m^-2`). -/
def surfaceChargeDensity (ε : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  -ε * deriv ψ 0

/-- Right-hand side of the Gouy–Chapman (Grahame) surface-charge–potential relation:
`σ_s = √(8 ε n_b k_B T) sinh(z e ψ₀ / (2 k_B T))` (units `C m^-2`). -/
def grahameRHS (z e n_b ε T kB : ℝ) (ψ₀ : ℝ) : ℝ :=
  Real.sqrt (8 * ε * n_b * kB * T) * Real.sinh (z * e * ψ₀ / (2 * kB * T))

/-- Auxiliary conserved quantity `E(x) = (ψ'(x))^2 - (4 n_b k_B T / ε) cosh(z e ψ(x) / (k_B T))`. -/
def firstIntegralEnergy (ψ : ℝ → ℝ) (z e n_b ε T kB : ℝ) (x : ℝ) : ℝ :=
  (deriv ψ x) ^ 2 - (4 * n_b * kB * T / ε) * Real.cosh (z * e * ψ x / (kB * T))

/-- Equilibrium Boltzmann number density of cations `n_+(x) = n_b exp(-z e ψ(x) / (k_B T))`
(units `m^-3`). -/
def boltzmannCationDensity (z e n_b T kB : ℝ) (ψ : ℝ) : ℝ :=
  n_b * Real.exp (-(z * e * ψ / (kB * T)))

/-- Equilibrium Boltzmann number density of anions `n_-(x) = n_b exp(z e ψ(x) / (k_B T))`
(units `m^-3`). -/
def boltzmannAnionDensity (z e n_b T kB : ℝ) (ψ : ℝ) : ℝ :=
  n_b * Real.exp (z * e * ψ / (kB * T))

/-- Space charge density of the diffuse layer `ρ(x) = z e (n_+(x) - n_-(x))` (units `C m^-3`),
where the cation valence is `+z` and the anion valence is `-z`. -/
def spaceChargeDensity (z e n_b T kB : ℝ) (ψ : ℝ) : ℝ :=
  z * e * (boltzmannCationDensity z e n_b T kB ψ - boltzmannAnionDensity z e n_b T kB ψ)

/-- Bundled Gouy–Chapman model on the half-line `x ≥ 0` with a planar interface at `x = 0`
and a semi-infinite symmetric `z:z` electrolyte at `x > 0`.

All positivity and regularity assumptions are explicit fields; `e` and `k_B` come from
`ChemLean.Kernel.PhysicalConstants` (with `eCharge_pos` and `kB_pos`).  The Poisson–Boltzmann
equation holds in the electrolyte `x > 0`, the potential and its derivative decay to zero
at infinity, and `ψ(0) = ψ₀`. -/
structure GouyChapmanModel where
  constants : PhysicalConstants
  z : ℝ
  z_pos : 0 < z
  n_b : ℝ
  n_b_pos : 0 < n_b
  ε : ℝ
  ε_pos : 0 < ε
  T : ℝ
  T_pos : 0 < T
  ψ : ℝ → ℝ
  ψ₀ : ℝ
  diff_potential : DifferentiableOn ℝ ψ (Set.Ici 0)
  diff_deriv : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0)
  diff_surface : DifferentiableAt ℝ ψ 0
  pb_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
    deriv (deriv ψ) x = poissonBoltzmannRHS z constants.eCharge n_b ε T constants.kB (ψ x)
  surface_eq : ψ 0 = ψ₀
  tendsto_potential : Filter.Tendsto ψ Filter.atTop (nhds 0)
  tendsto_deriv : Filter.Tendsto (deriv ψ) Filter.atTop (nhds 0)
  convention : QuantityConvention := siUnitsConvention

/-- Surface charge density `σ_s` of a bundled Gouy–Chapman model (units `C m^-2`). -/
def GouyChapmanModel.sigmaS (M : GouyChapmanModel) : ℝ :=
  surfaceChargeDensity M.ε M.ψ

end

end GOUYCHAP
