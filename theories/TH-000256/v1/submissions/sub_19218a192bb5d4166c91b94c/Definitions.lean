import ChemLean.Kernel.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# First-order reduced density matrix (TH-000256) — definitions

The position measure is arbitrary, so the spin-suppressed real-space statement and
its spin-resolved extension share the same interface.  An `n + 1` electron
wavefunction is split into its first position and a `Fin n` tail.  Its assembled
form is used only to state exchange antisymmetry; the reduced kernel integrates
precisely over the tail.

基组部分区分有限基组表示核与精确全空间核。`dualContraction` 与
`inverseContraction` 分别对应卡片中的对偶基收缩和逆重叠矩阵收缩；二者的
等价性不要求基组完备。普通矩阵逆只用于重叠矩阵可逆的情形，线性相关基组
所需的伪逆不在本工件中定义。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM1

variable {R : Type*} [MeasurableSpace R]

/-- Product measure for the coordinates of electrons `2, …, n + 1`. -/
def tailMeasure (μ : Measure R) (n : ℕ) : Measure (Fin n → R) :=
  Measure.pi fun _ => μ

/-- Reassemble a split amplitude as an amplitude on `Fin (n + 1) → R`. -/
def assemble {n : ℕ} (Ψ : R → (Fin n → R) → ℂ) : (Fin (n + 1) → R) → ℂ :=
  fun x => Ψ (x 0) (Fin.tail x)

/-- Exchange antisymmetry for every pair of distinct electronic coordinates. -/
def Antisymmetric {n : ℕ} (Ψ : R → (Fin n → R) → ℂ) : Prop :=
  ∀ i j : Fin (n + 1), i ≠ j → ∀ x : Fin (n + 1) → R,
    assemble Ψ (x ∘ Equiv.swap i j) = -assemble Ψ x

/-- A normalized antisymmetric `(n + 1)`-electron real-space wavefunction.

归一化采用第一坐标与其余坐标的迭代积分；这与卡片中的
$∫|\Psi|²dr_1\cdots dr_N=1$ 相对应。 -/
structure ElectronWavefunction (μ : Measure R) (n : ℕ) where
  amplitude : R → (Fin n → R) → ℂ
  normalized : ∫ r, ∫ z, ‖amplitude r z‖ ^ 2 ∂tailMeasure μ n ∂μ = 1
  antisymmetric : Antisymmetric amplitude

/-- Real-space first-order reduced density matrix
$γ_1(r,r')=(n+1)∫\Psi^*(r',z)\Psi(r,z)dz$. -/
def gamma1 (μ : Measure R) (n : ℕ) (Ψ : R → (Fin n → R) → ℂ)
    (r r' : R) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * ∫ z, conj (Ψ r' z) * Ψ r z ∂tailMeasure μ n

/-- The real-valued diagonal electron density
$ρ(r)=(n+1)∫|\Psi(r,z)|²dz$. -/
def electronDensity (μ : Measure R) (n : ℕ) (Ψ : R → (Fin n → R) → ℂ)
    (r : R) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∫ z, ‖Ψ r z‖ ^ 2 ∂tailMeasure μ n

/-- Atomic-unit convention for the reduced kernel and its diagonal density. -/
def quantityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "gamma_1(r,r'), rho(r)"
  unit := "bohr^-3"
  reference := "spin-suppressed real space; N electrons; atomic units"

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Overlap matrix $S_{\mu\nu}=∫χ_\mu^*χ_\nu$. -/
def overlapMatrix (μ : Measure R) (χ : ι → R → ℂ) : Matrix ι ι ℂ :=
  fun a b => ∫ r, conj (χ a r) * χ b r ∂μ

/-- Matrix elements of the integral operator with kernel `K`:
$K_{\mu\nu}=∫∫χ_\mu(r)^*K(r,r')χ_\nu(r')dr'dr$. -/
def kernelMatrix (μ : Measure R) (K : R → R → ℂ) (χ : ι → R → ℂ) :
    Matrix ι ι ℂ :=
  fun a b => ∫ r, conj (χ a r) * (∫ r', K r r' * χ b r' ∂μ) ∂μ

/-- Canonical dual basis in the span of `χ`, written with the inverse overlap.
The ordinary inverse is used only when the overlap is invertible. -/
def canonicalDual (S : Matrix ι ι ℂ) (χ : ι → R → ℂ) : ι → R → ℂ :=
  fun μ r => ∑ ρ, χ ρ r * S⁻¹ ρ μ

/-- Finite-basis kernel obtained by contraction in the dual basis. -/
def dualContraction (D : Matrix ι ι ℂ) (dual : ι → R → ℂ)
    (r r' : R) : ℂ :=
  ∑ μ, ∑ ν, D μ ν * dual μ r * conj (dual ν r')

/-- The equivalent primal-basis contraction
$χ(r)(S^{-1}DS^{-1})χ(r')^*$. -/
def inverseContraction (S D : Matrix ι ι ℂ) (χ : ι → R → ℂ)
    (r r' : R) : ℂ :=
  ∑ ρ, ∑ σ, χ ρ r * (S⁻¹ * D * S⁻¹) ρ σ * conj (χ σ r')

/-- Primal-basis contraction, which is the orthonormal special case. -/
def primalContraction (D : Matrix ι ι ℂ) (χ : ι → R → ℂ)
    (r r' : R) : ℂ :=
  ∑ μ, ∑ ν, D μ ν * χ μ r * conj (χ ν r')

end RDM1
