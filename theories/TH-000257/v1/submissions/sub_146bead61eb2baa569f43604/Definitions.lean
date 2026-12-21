import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Second-order reduced density matrix (2-RDM): definitions
(TH-000257, RDM2)

This module fixes the notation for the spin-free N-electron wavefunction and
its second-order reduced density matrix, and for the finite-basis contraction
machinery described in the theory card.

The real-space objects are formalized on an abstract product configuration
space `(X × X) × Y`: the first factor `X × X` carries the two distinguished
electron coordinates `r₁, r₂`, while `Y` is the joint configuration space of
the remaining `N - 2` electrons.  The pair density and the 2-RDM are obtained
by integrating over `Y` (and, for the 1-RDM, over the second distinguished
coordinate).  No specific form of `X`, `Y`, or of the coordinate measure is
assumed beyond measurability and, for the Fubini theorem, σ-finiteness.

The finite-basis part is carried out in the one-particle Hilbert space
`EuclideanSpace ℂ (Fin n)` and its tensor square.  A basis `χ` is an arbitrary,
not necessarily orthonormal, `Basis (Fin n) ℂ (OneParticleSpace n)`; its Gram
matrix is `overlap n χ`, and the dual basis is constructed by the Riesz
representation of the dual basis (equivalently, by the inverse Gram matrix).
-/

namespace RDM2

open MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate TensorProduct
open Complex Module

noncomputable section

/-- The atomic-unit convention recorded for numerical assignments: lengths in
bohr and energies in hartree.  The main definitions and theorems below are
scale-free and do not evaluate numerical lengths or energies. -/
def atomicUnitsConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "a.u."
  unit := "bohr (length), hartree (energy)"
  reference := "spin-suppressed electronic wavefunction; ħ = m_e = e = 4πε₀ = 1"

/-- The two-particle reduced density-matrix kernel in real space,
`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',y) Ψ(r₁,r₂,y) dy`,
where `y` denotes the coordinates of the remaining `N-2` electrons. -/
noncomputable def twoRDM
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ)
    (Ψ : (X × X) × Y → ℂ) (a a' : X × X) : ℂ :=
  ((N * (N - 1) : ℕ) : ℂ) * ∫ y : Y, star (Ψ (a', y)) * Ψ (a, y) ∂ν

/-- The diagonal of the 2-RDM, namely the pair density
`γ₂(r₁,r₂) = γ₂(r₁,r₂,r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,y)|² dy`. -/
noncomputable def pairDensity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ)
    (Ψ : (X × X) × Y → ℂ) (a : X × X) : ℝ :=
  ((N * (N - 1) : ℕ) : ℝ) * ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν

/-- The first-order reduced density matrix obtained by contracting one
coordinate of the 2-RDM:
`γ₁(r₁,r₁') = (N-1)⁻¹ ∫ γ₂(r₁,r₂,r₁',r₂) dr₂`. -/
noncomputable def oneRDM
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (N : ℕ)
    (Ψ : (X × X) × Y → ℂ) (r r' : X) : ℂ :=
  (((N - 1 : ℕ)) : ℂ)⁻¹ * ∫ r2 : X, twoRDM ν N Ψ (r, r2) (r', r2) ∂μ

/-- Antisymmetry under the exchange of the two distinguished electron
coordinates.  This is the transposition part of the full N-electron
antisymmetry that enters the pair-density conclusions. -/
def PairExchangeAntisymmetric
    {X Y : Type*} (Ψ : (X × X) × Y → ℂ) : Prop :=
  ∀ (x x' : X) (y : Y), Ψ ((x', x), y) = - Ψ ((x, x'), y)

/-- The L²-normalization predicate for a spin-free N-electron wavefunction on
the product configuration space `(X × X) × Y`. -/
def IsNormalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (Ψ : (X × X) × Y → ℂ) : Prop :=
  Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p)) ((μ.prod μ).prod ν) ∧
    (∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν)) = 1

/-- The rank-one linear operator `x ↦ ⟪w,x⟫ • v`. -/
noncomputable def rankOne
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (v w : W) : W →ₗ[ℂ] W where
  toFun x := ⟪w, x⟫_ℂ • v
  map_add' x y := by simp [inner_add_right, add_smul]
  map_smul' c x := by simp [inner_smul_right, smul_smul]

/-- A finite-dimensional complex one-particle Hilbert space with `n` basis
functions. -/
abbrev OneParticleSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The two-particle (tensor-product) space on which the finite-basis 2-RDM
acts. -/
abbrev TwoParticleSpace (n : ℕ) :=
  OneParticleSpace n ⊗[ℂ] OneParticleSpace n

/-- The one-particle overlap matrix `S_{μν} = ⟨χ_μ|χ_ν⟩` of a finite
one-particle basis. -/
noncomputable def overlap
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.gram ℂ (χ : Fin n → OneParticleSpace n)

/-- The inverse overlap matrix `S⁻¹` used for the dual-basis contraction. -/
noncomputable def overlapInv
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (overlap n χ)⁻¹

/-- The dual-basis vectors `χ̃^μ`, defined by the Riesz representative of the
algebraic dual basis of `χ`; equivalently they satisfy
`⟨χ̃^μ, χ_ν⟩ = δ^μ_ν`. -/
noncomputable def dualBasisVec
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i : Fin n) :
    OneParticleSpace n :=
  (InnerProductSpace.toDual ℂ (OneParticleSpace n)).symm
    (LinearMap.toContinuousLinearMap (χ.dualBasis i))

/-- The two-particle product basis `χ_μ ⊗ χ_ν` in the tensor square. -/
noncomputable def twoBasis
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    Basis (Fin n × Fin n) ℂ (TwoParticleSpace n) :=
  χ.tensorProduct χ

/-- The dual two-particle product basis `χ̃^μ ⊗ χ̃^ν`. -/
noncomputable def dualProductBasisVec
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n))
    (i : Fin n × Fin n) : TwoParticleSpace n :=
  dualBasisVec n χ i.1 ⊗ₜ[ℂ] dualBasisVec n χ i.2

end

end RDM2
