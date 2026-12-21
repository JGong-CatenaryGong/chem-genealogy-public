import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sommerfeld free-electron Fermi sphere and density of states: definitions
(TH-000272, SOMMERFELD)

This file defines the zero-temperature, three-dimensional, spin-1/2 free
electron gas of the theory card.  The electron number density is
`n = N/V`; the continuum thermodynamic-limit density determined by the Fermi
wavevector is `n = k_F^3/(3 π^2)`; the one-electron dispersion is
`ε(k) = ℏ^2 |k|^2/(2m)`; and the density of states per unit volume including
both spins is the card's square-root function

`g(ε) = (1/(2π^2)) (2m/ℏ^2)^(3/2) √ε` for `ε ≥ 0`, and `0` for `ε < 0`.

The integrated density of states `∫_0^ε g` is defined both by its closed form
and, independently, by counting the continuum k-space states with
`ε(k) ≤ ε`.  The Fermi wavevector `k_F` is related to the density by
`n = k_F^3/(3π^2)`, and the Fermi energy is
`E_F = ℏ^2 k_F^2/(2m) = ℏ^2 (3π^2 n)^(2/3)/(2m)`.

All real-valued functions use coherent SI numerical values.  The unit
convention (number density `m^-3`, wavevector `m^-1`, energy `J`, density of
states `J^-1 m^-3`) is recorded by `sommerfeldConvention`, and the SI
dimensions of the principal quantities are given by `numberDensityDimension`,
`fermiWavevectorDimension`, `fermiEnergyDimension`, and
`densityOfStatesDimension`.

中文摘要：本文件定义理论卡中零温三维自旋 1/2 自由电子气：电子数密度
`n = N/V`、热力学极限关系 `n = k_F^3/(3π^2)`、单电子色散
`ε(k) = ℏ^2 |k|^2/(2m)`、包含两种自旋的单位体积态密度 `g(ε)`、积分态
密度（同时用闭式与 k 空间连续态计数定义）、Fermi 波矢与 Fermi 能。所有
实值函数采用相干 SI 数值，单位约定由 `sommerfeldConvention` 记录。
-/

namespace Sommerfeld

open ChemLean.Kernel

/-- SI dimension of electron number density: `m^-3`, i.e. `L^-3`. -/
def numberDensityDimension : Dimension := -Dimension.volume

/-- SI dimension of a wavevector: `m^-1`, i.e. `L^-1`. -/
def fermiWavevectorDimension : Dimension := Dimension.wavenumber

/-- SI dimension of an energy: `J`. -/
def fermiEnergyDimension : Dimension := Dimension.energy

/-- SI dimension of a density of states per unit volume: `J^-1 m^-3`. -/
def densityOfStatesDimension : Dimension :=
  -(Dimension.energy + Dimension.volume)

/-- Unit and reference-state convention for the Sommerfeld gas:
number density in `m^-3`, wavevector in `m^-1`, energies in `J`, and density
of states in `J^-1 m^-3`, with the zero of energy at the free-particle band
bottom. -/
def sommerfeldConvention : QuantityConvention where
  symbol := "n, k_F, ε, E_F, g"
  unit := "n: m^-3; k_F: m^-1; ε and E_F: J; g: J^-1 m^-3"
  reference := "continuum free-electron gas, band bottom ε = 0"

/-- Spin degeneracy of a spin-1/2 electron: two spin states. -/
def spinDegeneracy : ℕ := 2

/-- Squared Euclidean norm `|k|^2` of a three-dimensional wavevector. -/
def wavevectorNormSq (k : Fin 3 → ℝ) : ℝ :=
  (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2

/-- The free quadratic one-electron dispersion `ε(k) = ℏ^2 |k|^2/(2m)`. -/
noncomputable def dispersion (m hbar : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  hbar ^ 2 * wavevectorNormSq k / (2 * m)

/-- The Fermi sphere: wavevectors with `|k| ≤ k_F`. -/
def inFermiSphere (kF : ℝ) (k : Fin 3 → ℝ) : Prop :=
  wavevectorNormSq k ≤ kF ^ 2

/-- Zero-temperature ground-state occupation.  Wavevectors inside the Fermi
sphere are doubly occupied (spin up and spin down); wavevectors outside are
empty. -/
noncomputable def groundStateOccupation (kF : ℝ) (k : Fin 3 → ℝ) : ℕ :=
  by classical exact if inFermiSphere kF k then spinDegeneracy else 0

/-- Electron number density `n = N/V`. -/
noncomputable def numberDensity (N V : ℝ) : ℝ := N / V

/-- The thermodynamic-limit number density determined by `k_F`:
`n = k_F^3/(3π^2)`. -/
noncomputable def numberDensityFromFermiWavevector (kF : ℝ) : ℝ :=
  kF ^ 3 / (3 * Real.pi ^ 2)

/-- Volume of the Fermi sphere in `k`-space. -/
noncomputable def fermiSphereVolume (kF : ℝ) : ℝ :=
  (4 * Real.pi / 3) * kF ^ 3

/-- Number of `k`-space states per unit volume of the periodic box: one state
per `(2π)^3/V`. -/
noncomputable def kSpaceStateDensity (V : ℝ) : ℝ :=
  V / (2 * Real.pi) ^ 3

/-- Number of one-electron states inside the Fermi sphere including both
spins, in the continuum thermodynamic-limit counting. -/
noncomputable def fermiSphereStateCount (V kF : ℝ) : ℝ :=
  (spinDegeneracy : ℝ) * kSpaceStateDensity V * fermiSphereVolume kF

/-- Density of states per unit volume including both spins:
`g(ε) = (1/(2π^2)) (2m/ℏ^2)^(3/2) √ε` for `ε ≥ 0`, and `0` for `ε < 0`. -/
noncomputable def densityOfStates (m hbar ε : ℝ) : ℝ :=
  if 0 ≤ ε then
    (1 / (2 * Real.pi ^ 2)) * (2 * m / hbar ^ 2) ^ ((3 : ℝ) / 2) * Real.sqrt ε
  else 0

/-- Integrated density of states per unit volume up to energy `ε`, in its
closed square-root form `(1/(3π^2)) (2mε/ℏ^2)^(3/2)` for `ε ≥ 0` and `0` for
`ε < 0`. -/
noncomputable def integratedDensityOfStates (m hbar ε : ℝ) : ℝ :=
  if 0 ≤ ε then
    (1 / (3 * Real.pi ^ 2)) * (2 * m * ε / hbar ^ 2) ^ ((3 : ℝ) / 2)
  else 0

/-- A factored antiderivative form of the integrated density of states:
`(1/(3π^2)) (2m/ℏ^2)^(3/2) ε^(3/2)` for the energy variable `ε`.  It agrees
with `integratedDensityOfStates` for `ε ≥ 0` and is the function used in the
fundamental-theorem-of-calculus proof that `g` is its derivative. -/
noncomputable def integratedDensityOfStatesFormula (m hbar ε : ℝ) : ℝ :=
  (1 / (3 * Real.pi ^ 2)) * (2 * m / hbar ^ 2) ^ ((3 : ℝ) / 2) *
    ε ^ ((3 : ℝ) / 2)

/-- The Fermi wavevector determined by the electron density `n`:
`k_F = (3π^2 n)^(1/3)`. -/
noncomputable def fermiWavevector (n : ℝ) : ℝ :=
  (3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)

/-- The Fermi energy from the Fermi wavevector: `E_F = ℏ^2 k_F^2/(2m)`. -/
noncomputable def fermiEnergy (m hbar kF : ℝ) : ℝ :=
  hbar ^ 2 * kF ^ 2 / (2 * m)

/-- The Fermi energy in the card's density form:
`E_F = ℏ^2 (3π^2 n)^(2/3)/(2m)`. -/
noncomputable def fermiEnergyOfDensity (m hbar n : ℝ) : ℝ :=
  hbar ^ 2 * (3 * Real.pi ^ 2 * n) ^ ((2 : ℝ) / 3) / (2 * m)

/-- Wavevector radius corresponding to the energy `ε`:
`k_max(ε) = √(2mε)/ℏ`. -/
noncomputable def kMaxFromEnergy (m hbar ε : ℝ) : ℝ :=
  Real.sqrt (2 * m * ε) / hbar

/-- Continuum density of states with energy at most `ε`, obtained by counting
the `k`-space states inside the sphere of radius `k_max(ε)` with both spin
states. -/
noncomputable def stateDensityUpToEnergy (m hbar ε : ℝ) : ℝ :=
  if 0 ≤ ε then
    (spinDegeneracy : ℝ) * (4 * Real.pi / 3) * (kMaxFromEnergy m hbar ε) ^ 3 /
      (2 * Real.pi) ^ 3
  else 0

end Sommerfeld
