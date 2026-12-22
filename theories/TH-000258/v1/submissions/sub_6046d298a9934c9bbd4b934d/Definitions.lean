import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Electron density from the first-order reduced density matrix: definitions
(TH-000258, DEN1)

This module formalizes the spin-suppressed one-particle density of an
`N`-electron system on a product configuration space.  The one-particle
position space is an arbitrary measurable space `X` with measure `μ`
(three-dimensional Euclidean space with Lebesgue measure is the intended
special case), and `N` is written as `n + 1`, so that the remaining `n`
electron coordinates form the product space `Fin n → X` with the product
measure `Measure.pi (fun _ => μ)`.

The one-particle position variable is `x : X`; the remaining coordinates are
`y : Fin n → X`.  A spin-suppressed `N`-electron wavefunction is a function
`Ψ : (Fin (n + 1) → X) → ℂ`; the first electron coordinate is inserted with
`Fin.cons x y`.  The first-order reduced density matrix (1-RDM) and its
diagonal electron density are

`γ₁(x, x') = (n + 1) ∫ Ψ*(x', y) Ψ(x, y) dy`,
`ρ(x) = γ₁(x, x) = (n + 1) ∫ |Ψ(x, y)|² dy`.

中文摘要：本模块定义无自旋 N 电子体系的一阶约化密度矩阵与电子密度。
单粒子位置空间为一般可测空间 `X`（三维欧氏空间配 Lebesgue 测度是预期
特例）；N 写成 `n + 1`，剩余 n 个电子坐标构成乘积空间 `Fin n → X`。
波函数 `Ψ : (Fin (n + 1) → X) → ℂ`，1-RDM 与电子密度由“对除第一个电子
外的全部坐标积分、乘以电子数 N”给出。
-/

namespace DEN1

open MeasureTheory
open scoped ComplexOrder ComplexConjugate

noncomputable section

/-- The atomic-unit convention recorded for the theory card: lengths in bohr
and energies in hartree.  The definitions and theorems below are scale-free and
do not evaluate numerical lengths or energies. -/
def atomicUnitsConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "a.u."
  unit := "bohr (length), hartree (energy)"
  reference := "spin-suppressed electronic wavefunction; ħ = m_e = e = 4πε₀ = 1"

/-- The first-order reduced density matrix (1-RDM) of a spin-suppressed
`(n + 1)`-electron wavefunction,
`γ₁(x, x') = (n + 1) ∫ Ψ*(x', y) Ψ(x, y) dy`,
where `y` runs over the coordinates of the remaining `n` electrons. -/
noncomputable def oneRDM
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ) (x x' : X) : ℂ :=
  ((n + 1 : ℕ) : ℂ) *
    ∫ y : Fin n → X, star (Ψ (Fin.cons x' y)) * Ψ (Fin.cons x y)
      ∂(Measure.pi (fun _ : Fin n => μ))

/-- The diagonal of the 1-RDM, i.e. the electron density
`ρ(x) = γ₁(x, x) = (n + 1) ∫ |Ψ(x, y)|² dy`,
where `y` runs over the coordinates of the remaining `n` electrons. -/
noncomputable def density
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ) (x : X) : ℝ :=
  ((n + 1 : ℕ) : ℝ) *
    ∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
      ∂(Measure.pi (fun _ : Fin n => μ))

/-- The same integral without the electron-number prefactor,
`x ↦ ∫ |Ψ(x, y)|² dy`.  It integrates to `1` for a normalized wavefunction,
which records the role of the prefactor `n + 1` in `density`. -/
noncomputable def densityWithoutPrefactor
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ) (x : X) : ℝ :=
  ∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
    ∂(Measure.pi (fun _ : Fin n => μ))

/-- The L²-normalization predicate for a spin-suppressed `(n + 1)`-electron
wavefunction on the product configuration space `Fin (n + 1) → X`. -/
def IsNormalized
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ) : Prop :=
  Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) ∧
    (∫ r : Fin (n + 1) → X, Complex.normSq (Ψ r)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 1

/-- Exchange antisymmetry of a spin-suppressed `N`-electron wavefunction.
It is stated on transpositions `Equiv.swap i j` (`i ≠ j`), which generate all
permutations; this is equivalent to the usual `Ψ(r ∘ σ) = sign(σ) Ψ(r)`
condition for finite `N`, and avoids a sign bookkeeping in the definition. -/
def IsAntisymmetric
    {X : Type*} {N : ℕ} (Ψ : (Fin N → X) → ℂ) : Prop :=
  ∀ (i j : Fin N), i ≠ j → ∀ (r : Fin N → X),
    Ψ (r ∘ Equiv.swap i j) = - Ψ r

end

end DEN1
