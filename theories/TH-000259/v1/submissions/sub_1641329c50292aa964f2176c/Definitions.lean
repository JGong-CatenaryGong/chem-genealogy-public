import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Electron pair density from the second-order reduced density matrix (TH-000259) — definitions

The one-particle coordinate type `X` is abstract and carries a measure `μ`; it may be a
spin-suppressed spatial coordinate space such as `ℝ³` with Lebesgue measure, or a space that
includes spin.  For `N = n + 2` electrons, `withPair r₁ r₂ z` inserts the two distinguished
coordinates `r₁, r₂` in the first two slots and the remaining `n` coordinates in `z`.

The second-order reduced density matrix kernel is defined by the card's reduction integral;
the electron pair density is its diagonal.  The nonnegative-integral version `pairDensityE`
is used to apply Tonelli's theorem without extra integrability assumptions.

电子坐标类型 `X` 保持抽象并带有测度 `μ`；它可以是忽略自旋的三维空间坐标（如带 Lebesgue
测度的 `ℝ³`），也可以包含自旋。对 `N = n + 2` 个电子，`withPair r₁ r₂ z` 把两个指定坐标
`r₁, r₂` 放在前两个位置，其余 `n` 个坐标放在 `z` 中。

二阶约化密度矩阵核由卡片中的约化积分定义；电子对密度是它的对角元。非负积分版本
`pairDensityE` 用于直接应用 Tonelli 定理，而不引入额外的可积性假设。
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

/-- Number of ordered electron pairs `N(N-1)`. -/
def orderedPairCount (N : ℕ) : ℕ := N * (N - 1)

/-- Number of unique electron pairs `N(N-1)/2`. -/
def uniquePairCount (N : ℕ) : ℕ := orderedPairCount N / 2

/-- Insert the two distinguished coordinates `r₁, r₂` in the first two slots of an
`N = n + 2` electron coordinate list, with the remaining `n` coordinates `z`. -/
def withPair {X : Type*} {n : ℕ} (r1 r2 : X) (z : Fin n → X) : Fin (n + 2) → X :=
  Fin.cons r1 (Fin.cons r2 z)

/-- Antisymmetry of an `N`-electron wavefunction under swapping any two electrons. -/
def IsAntisymmetric {X : Type*} {N : ℕ} (Ψ : (Fin N → X) → ℂ) : Prop :=
  ∀ (i j : Fin N) (x : Fin N → X), i ≠ j →
    Ψ (fun k => x (Equiv.swap i j k)) = - Ψ x

/-- Normalization `∫⁻ |Ψ|² = 1` with respect to the `N`-fold product measure. -/
def IsNormalized {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)
    (Ψ : (Fin N → X) → ℂ) : Prop :=
  ∫⁻ x : Fin N → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
    ∂(Measure.pi fun _ : Fin N => μ) = 1

/-- The second-order reduced density matrix kernel
`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`. -/
def twoRDM {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  (orderedPairCount (n + 2) : ℂ) *
    ∫ z : Fin n → X,
      conj (Ψ (withPair r1' r2' z)) * Ψ (withPair r1 r2 z)
        ∂(Measure.pi fun _ : Fin n => μ)

/-- The diagonal electron pair density
`γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`. -/
def pairDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ :=
  (orderedPairCount (n + 2) : ℝ) *
    ∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
      ∂(Measure.pi fun _ : Fin n => μ)

/-- The unnormalized inner integral, written as an extended nonnegative integral. -/
def rawPairDensityE {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ≥0∞ :=
  ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r1 r2 z)‖ ^ 2)
    ∂(Measure.pi fun _ : Fin n => μ)

/-- The pair density written as an extended nonnegative integral. -/
def pairDensityE {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ≥0∞ :=
  (orderedPairCount (n + 2) : ℝ≥0∞) * rawPairDensityE μ n Ψ r1 r2

/-- Measurable equivalence splitting an `n+2`-electron coordinate list into the first two
coordinates and the remaining `n` coordinates. -/
def pairConfigEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    ((X × X) × (Fin n → X)) ≃ᵐ (Fin (n + 2) → X) :=
  (MeasurableEquiv.prodAssoc (α := X) (β := X) (γ := Fin n → X)).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm)).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) 0).symm))

/-- Atomic-unit convention recorded for the spin-suppressed pair density. -/
def atomicUnits : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ₂",
    unit := "bohr⁻⁶ (spin-suppressed pair density)",
    reference := "atomic units: length in bohr, energy in hartree" }

/-- Dimension of the spin-suppressed three-dimensional pair density, `L⁻⁶`. -/
def pairDensityDim : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.volume (-2)

end PDEN2
