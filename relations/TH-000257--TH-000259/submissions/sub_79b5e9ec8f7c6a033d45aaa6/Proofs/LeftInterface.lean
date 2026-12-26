/-
Interface copy — LEFT theory.

Source: TH-000257 "Second-Order Reduced Density Matrix (2-RDM)" (RDM2),
theory_version = 1, submission_id = sub_146bead61eb2baa569f43604,
repo_commit = 88180b9037190c036088820652ce3a6769f80576,
repo_path = theories/TH-000257/v1/submissions/sub_146bead61eb2baa569f43604.

Verbatim concatenation of the accepted artifact's `Definitions.lean`, `Statements.lean`,
`Proofs/Witness.lean`, `Proofs.lean` and `Theory.lean` (in dependency order); only the
local `import` lines were hoisted to the top, no declaration name or signature is changed
and no proof is edited.
-/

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
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/- ===== verbatim copy: left `Definitions.lean` ===== -/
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


/- ===== verbatim copy: left `Statements.lean` ===== -/
/-!
# Second-order reduced density matrix (2-RDM): statements and proofs
(TH-000257, RDM2)

This file proves the real-space normalization of the diagonal 2-RDM (the pair
density), its positivity and antisymmetry consequences, the contraction to the
first-order reduced density matrix, and the finite-basis contraction theorem
for a not necessarily orthonormal one-particle basis.  The central result is
`RDM2.pairDensity_trace`:

`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)` whenever `Ψ` is normalized,

which is the trace normalization stated in the theory card.  The proof is the
Fubini theorem applied to the L²-normalized wavefunction.  The finite-basis
part is the dual-basis expansion

`G = ∑_{i,j} ⟨p_i, G p_j⟩ |q_i⟩⟨q_j|`,

where `p` is the product basis `χ_μ ⊗ χ_ν` and `q` is the dual product basis,
which is exactly the contraction formula of the theory card.

中文摘要：本文件证明 2-RDM 对角元（电子对密度）的迹归一化
`∫∫ γ₂ = N(N-1)`、非负性、反对称波函数给出的 Pauli 空穴与交换对称性、
一阶约化密度矩阵的收缩及其迹 `N`，以及非正交基下的有限基 2-RDM 收缩公式。
主定理 `RDM2.pairDensity_trace` 由 Fubini 定理得到。
-/

namespace RDM2

open MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate TensorProduct
open Complex Module

noncomputable section

/-! ## Real-space pair density and its normalization -/

/-- The pair density is nonnegative. -/
theorem pairDensity_nonneg
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a : X × X) :
    0 ≤ pairDensity ν N Ψ a := by
  unfold pairDensity
  refine mul_nonneg ?_ ?_
  · exact Nat.cast_nonneg _
  · exact integral_nonneg (fun y => Complex.normSq_nonneg _)

/-- The diagonal of the 2-RDM is the pair density: the integral of
`Ψ*(a,y) Ψ(a,y) = |Ψ(a,y)|²` over the remaining coordinates. -/
theorem twoRDM_diag_eq_pairDensity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a : X × X) :
    twoRDM ν N Ψ a a = (pairDensity ν N Ψ a : ℂ) := by
  unfold twoRDM pairDensity
  have hpoint : ∀ y : Y, star (Ψ (a, y)) * Ψ (a, y) =
      (Complex.normSq (Ψ (a, y)) : ℂ) := by
    intro y
    rw [Complex.star_def]
    exact (Complex.normSq_eq_conj_mul_self (z := Ψ (a, y))).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have h2 : (∫ y : Y, (Complex.normSq (Ψ (a, y)) : ℂ) ∂ν)
      = ((∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [h2]
  norm_num

/-- **Trace normalization of the pair density.**
If `Ψ` is L²-normalized on the product configuration space, then
`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)`.  This is the central real-space statement of
the theory card. -/
theorem pairDensity_trace
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (_hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν))
    (hnorm : ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) = 1) :
    ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) = ((N * (N - 1) : ℕ) : ℝ) := by
  have h1 : (∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ))
      = ((N * (N - 1) : ℕ) : ℝ) *
          ∫ a : X × X, ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν ∂(μ.prod μ) := by
    simp [pairDensity, integral_const_mul]
  rw [h1]
  have hfub : (∫ a : X × X, ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν ∂(μ.prod μ))
      = ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) :=
    (MeasureTheory.integral_prod (fun p : (X × X) × Y => Complex.normSq (Ψ p)) hint).symm
  rw [hfub, hnorm]
  ring

/-- The same trace identity stated with the bundled normalization predicate
`IsNormalized`. -/
theorem pairDensity_trace_of_isNormalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (h : IsNormalized μ ν Ψ) :
    ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) = ((N * (N - 1) : ℕ) : ℝ) :=
  pairDensity_trace hN Ψ h.1 h.2

/-- The pair density is integrable on the two-coordinate space as soon as the
wavefunction is L²-integrable on the full configuration space. -/
theorem integrable_pairDensity_of_normalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν)) :
    Integrable (pairDensity ν N Ψ) (μ.prod μ) := by
  have h1 : Integrable (fun a : X × X => ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν)
      (μ.prod μ) :=
    hint.integral_prod_left
  exact h1.const_mul ((N * (N - 1) : ℕ) : ℝ)

/-! ## Reduction to the first-order reduced density matrix -/

/-- The diagonal of the 1-RDM as the integral of the pair density over the
second electron coordinate. -/
theorem oneRDM_diag_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (N : ℕ) (Ψ : (X × X) × Y → ℂ) (r : X) :
    oneRDM μ ν N Ψ r r =
      (((N - 1 : ℕ)) : ℂ)⁻¹ * ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) := by
  unfold oneRDM
  congr 1
  have h : (∫ r2 : X, twoRDM ν N Ψ (r, r2) (r, r2) ∂μ)
      = ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) := by
    simp_rw [twoRDM_diag_eq_pairDensity]
    exact integral_ofReal
  rw [h]

/-- The trace of the 1-RDM is the electron number `N`, a consequence of the
pair-density trace identity and the contraction formula of the theory card. -/
theorem oneRDM_trace
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν))
    (hnorm : ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) = 1) :
    ∫ r : X, oneRDM μ ν N Ψ r r ∂μ = (N : ℂ) := by
  have hdiag : ∀ r : X, oneRDM μ ν N Ψ r r =
      (((N - 1 : ℕ)) : ℂ)⁻¹ * ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) :=
    fun r => oneRDM_diag_eq N Ψ r
  simp_rw [hdiag]
  rw [integral_const_mul]
  have hreal : (∫ r : X, ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) ∂μ)
      = ((∫ r : X, ∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ ∂μ : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hreal]
  have hpint : Integrable (pairDensity ν N Ψ) (μ.prod μ) :=
    integrable_pairDensity_of_normalized N Ψ hint
  have hfub : (∫ r : X, ∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ ∂μ)
      = ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (pairDensity ν N Ψ) hpint).symm
  rw [hfub, pairDensity_trace hN Ψ hint hnorm]
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) hN
  have hNm1 : (N - 1 : ℕ) ≠ 0 := (Nat.sub_pos_of_lt hN1).ne'
  have hcast : (((N - 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hNm1
  have hcoef : (((N - 1 : ℕ)) : ℂ)⁻¹ * ((((N * (N - 1) : ℕ) : ℝ) : ℂ)) = (N : ℂ) := by
    norm_num
    rw [mul_comm (N : ℂ) (((N - 1 : ℕ)) : ℂ)]
    rw [← mul_assoc, inv_mul_cancel₀ hcast, one_mul]
  exact hcoef

/-! ## Consequences of antisymmetry -/

/-- **Pauli hole.**  If `Ψ` is antisymmetric under the exchange of the two
distinguished coordinates, the pair density vanishes at electron coalescence:
`γ₂(r,r) = 0`. -/
theorem pairDensity_diag_eq_zero_of_antisymm
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hanti : PairExchangeAntisymmetric Ψ) (x : X) :
    pairDensity ν N Ψ (x, x) = 0 := by
  have hzero : ∀ y : Y, Ψ ((x, x), y) = 0 := by
    intro y
    have h := hanti x x y
    have h' : Ψ ((x, x), y) = - Ψ ((x, x), y) := by simpa using h
    exact (CharZero.eq_neg_self_iff).mp h'
  unfold pairDensity
  have : (fun y : Y => Complex.normSq (Ψ ((x, x), y))) = fun _ => 0 := by
    funext y
    simp [hzero y]
  rw [this]
  simp

/-- Antisymmetry under the exchange of the two distinguished coordinates makes
the 2-RDM invariant under the simultaneous swap of both bra and ket pairs. -/
theorem twoRDM_swap_of_antisymm
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hanti : PairExchangeAntisymmetric Ψ) (x x' y y' : X) :
    twoRDM ν N Ψ (y, x) (y', x') = twoRDM ν N Ψ (x, y) (x', y') := by
  unfold twoRDM
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  dsimp only
  rw [hanti x' y' r, hanti x y r]
  simp

/-- Hermiticity of the 2-RDM kernel:
`γ₂(a',a) = γ₂(a,a')*`. -/
theorem twoRDM_hermitian
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a a' : X × X) :
    star (twoRDM ν N Ψ a' a) = twoRDM ν N Ψ a a' := by
  have hstar : star (∫ y : Y, star (Ψ (a, y)) * Ψ (a', y) ∂ν)
      = ∫ y : Y, star (Ψ (a', y)) * Ψ (a, y) ∂ν := by
    rw [Complex.star_def]
    rw [← integral_conj]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    simp [mul_comm]
  unfold twoRDM
  rw [star_mul, star_natCast, mul_comm]
  exact congrArg (fun z => ((N * (N - 1) : ℕ) : ℂ) * z) hstar

/-! ## Finite-basis contraction -/

theorem rankOne_apply
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (v w x : W) : rankOne v w x = ⟪w, x⟫_ℂ • v := rfl

/-- **General dual-basis expansion.**  If `p` is a finite basis of a complex
inner-product space `W` and `q` is a biorthogonal family
(`⟪q i, p j⟫ = δ i j`), then every linear operator is the sum of its matrix
elements in the `p`-basis times the rank-one operators formed from the dual
family `q`.  This is the basis-contraction identity of the theory card. -/
theorem basis_expansion_of_dual
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Basis ι ℂ W) (q : ι → W)
    (hbiorth : ∀ i j, ⟪q i, p j⟫_ℂ = if i = j then 1 else 0)
    (G : W →ₗ[ℂ] W) :
    G = ∑ i, ∑ j, ⟪p i, G (p j)⟫_ℂ • rankOne (q i) (q j) := by
  ext x
  have hrepr : ∀ j, p.repr x j = ⟪q j, x⟫_ℂ := by
    intro j
    conv_rhs => rw [← p.sum_repr x]
    simp only [inner_sum, inner_smul_right]
    simp [hbiorth j]
  have hp : x = ∑ j, ⟪q j, x⟫_ℂ • p j := by
    calc x = ∑ j, p.repr x j • p j := (p.sum_repr x).symm
      _ = ∑ j, ⟪q j, x⟫_ℂ • p j := by simp [hrepr]
  have hq : ∀ y : W, y = ∑ i, ⟪p i, y⟫_ℂ • q i := by
    intro y
    apply InnerProductSpace.ext_inner_left_basis p
    intro k
    rw [inner_sum]
    simp only [inner_smul_right]
    have hinner : ∀ i, ⟪p k, q i⟫_ℂ = if i = k then 1 else 0 := by
      intro i
      rw [← inner_conj_symm, hbiorth i k]
      by_cases h : i = k <;> simp [h]
    simp_rw [hinner]
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ k) h
  calc
    G x = G (∑ j, ⟪q j, x⟫_ℂ • p j) := by
      exact congrArg G hp
    _ = ∑ j, ⟪q j, x⟫_ℂ • G (p j) := by simp only [map_sum, map_smul]
    _ = ∑ j, ⟪q j, x⟫_ℂ • ∑ i, ⟪p i, G (p j)⟫_ℂ • q i := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (fun z => ⟪q j, x⟫_ℂ • z) (hq (G (p j)))
    _ = ∑ j, ∑ i, (⟪q j, x⟫_ℂ * ⟪p i, G (p j)⟫_ℂ) • q i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul]
    _ = ∑ i, ∑ j, (⟪q j, x⟫_ℂ * ⟪p i, G (p j)⟫_ℂ) • q i := by
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (⟪p i, G (p j)⟫_ℂ * ⟪q j, x⟫_ℂ) • q i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_comm]
    _ = (∑ i, ∑ j, ⟪p i, G (p j)⟫_ℂ • rankOne (q i) (q j)) x := by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [← smul_smul]

/-- The Gram matrix of a basis is Hermitian. -/
theorem overlap_isHermitian
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    (overlap n χ).IsHermitian := by
  unfold overlap
  exact Matrix.isHermitian_gram (𝕜 := ℂ) (χ : Fin n → OneParticleSpace n)

/-- The Gram matrix of a basis is positive definite. -/
theorem overlap_posDef
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    (overlap n χ).PosDef := by
  unfold overlap
  exact Matrix.posDef_gram_of_linearIndependent χ.linearIndependent

/-- The overlap matrix of a basis is invertible. -/
theorem overlap_isUnit
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    IsUnit (overlap n χ) :=
  (overlap_posDef n χ).isUnit

/-- Entrywise identity behind the dual-basis construction:
`∑_k conj((S⁻¹)_{k i}) S_{k j} = δ_{i j}`. -/
theorem sum_inv_entry
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i j : Fin n) :
    (∑ k, star (overlapInv n χ k i) * (overlap n χ) k j) = if i = j then 1 else 0 := by
  have hSinv : (overlapInv n χ).IsHermitian := by
    unfold overlapInv
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv]
    rw [overlap_isHermitian n χ]
  have hdet : IsUnit (overlap n χ).det :=
    (Matrix.isUnit_iff_isUnit_det (overlap n χ)).mp (overlap_isUnit n χ)
  calc
    (∑ k, star (overlapInv n χ k i) * (overlap n χ) k j)
        = ∑ k, overlapInv n χ i k * (overlap n χ) k j := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hSinv.apply i k]
    _ = if i = j then 1 else 0 := by
          have hmul : (overlapInv n χ) * (overlap n χ) = 1 := by
            unfold overlapInv
            exact Matrix.nonsing_inv_mul _ hdet
          have h := congrFun (congrFun hmul i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The vectors `χ̃^μ` are biorthogonal to the original basis:
`⟨χ̃^μ, χ_ν⟩ = δ^μ_ν`. -/
theorem dualBasisVec_biorth
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i j : Fin n) :
    ⟪dualBasisVec n χ i, χ j⟫_ℂ = if i = j then 1 else 0 := by
  unfold dualBasisVec
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Basis.dualBasis_apply_self]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The dual basis obtained from the algebraic dual basis is exactly the
`S⁻¹`-combination `χ̃^μ = ∑_ν (S⁻¹)_{ν μ} χ_ν`. -/
theorem dualBasisVec_eq_sInv_sum
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i : Fin n) :
    dualBasisVec n χ i = ∑ j, overlapInv n χ j i • χ j := by
  apply InnerProductSpace.ext_inner_right_basis χ
  intro k
  rw [dualBasisVec_biorth]
  rw [sum_inner]
  simp only [inner_smul_left]
  have hgram : ∀ j : Fin n, ⟪χ j, χ k⟫_ℂ = (overlap n χ) j k := by
    intro j
    unfold overlap
    rw [Matrix.gram_apply]
  simp_rw [hgram]
  exact (sum_inv_entry n χ i k).symm

/-- The dual product basis is biorthogonal to the product basis:
`⟨χ̃^μ ⊗ χ̃^ν, χ_λ ⊗ χ_κ⟩ = δ^μ_λ δ^ν_κ`. -/
theorem dualProductBasisVec_biorth
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n))
    (i j : Fin n × Fin n) :
    ⟪dualProductBasisVec n χ i, twoBasis n χ j⟫_ℂ = if i = j then 1 else 0 := by
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  simp [dualProductBasisVec, twoBasis, Basis.tensorProduct_apply, dualBasisVec_biorth]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

/-- **Finite-basis contraction formula for the 2-RDM.**
For an operator `G` on the two-particle space, with `p_{μν} = χ_μ ⊗ χ_ν` and
dual `q_{μν} = χ̃^μ ⊗ χ̃^ν`,

`G = ∑_{μνλκ} ⟨p_{μν}, G p_{λκ}⟩ |q_{μν}⟩⟨q_{λκ}|`.

This is the card's real-space contraction formula written in the finite
product basis. -/
theorem twoRDM_basis_expansion
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n))
    (G : TwoParticleSpace n →ₗ[ℂ] TwoParticleSpace n) :
    G = ∑ i : Fin n × Fin n, ∑ j : Fin n × Fin n,
      ⟪twoBasis n χ i, G (twoBasis n χ j)⟫_ℂ •
        rankOne (dualProductBasisVec n χ i) (dualProductBasisVec n χ j) :=
  basis_expansion_of_dual (twoBasis n χ) (dualProductBasisVec n χ)
    (dualProductBasisVec_biorth n χ) G

end

end RDM2


/- ===== verbatim copy: left `Proofs/Witness.lean` ===== -/
/-!
# Concrete witnesses and nontriviality checks (TH-000257, RDM2)

This module supplies concrete instances showing that the hypotheses of the
main theorems are satisfiable and that the conclusions are non-vacuous.

* The finite configuration-space witness on `Fin 4 × Fin 4 × Unit` with
  `N = 2` has a nonzero antisymmetric, normalized wavefunction; its pair
  density satisfies the trace identity `∫∫ γ₂ = 2` and is nonzero at a
  configuration while vanishing on the diagonal (Pauli hole).
* The one-particle basis witness is the nonorthonormal basis
  `χ₀ = 2 e₀` of the one-dimensional space; its overlap is `4` and its dual
  basis vector is `(1/2) e₀`.  The induced two-particle product basis has
  norm squared `16`, its dual has norm squared `1/16`, and the concrete
  contraction identity holds.

中文摘要：本模块给出主定理假设的可满足性与结论非平凡性的具体见证：有限配置
空间上的归一化反对称波函数满足 `∫∫ γ₂ = 2`，并在对角线上为零；一维非正交
基 `χ₀ = 2 e₀` 的重叠为 4、对偶基为 `(1/2) e₀`，验证有限基收缩公式。
-/

namespace RDM2

open MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate TensorProduct
open Complex Module

noncomputable section

/-! ## A finite configuration-space witness -/

/-- A normalized, pair-exchange antisymmetric two-electron wavefunction on
four discrete positions and one auxiliary coordinate.  The nonzero components
are `(0,1)`, `(1,0)`, `(2,3)`, `(3,2)` with amplitudes `1/2, -1/2, 1/2, -1/2`. -/
noncomputable def witnessPsi (p : (Fin 4 × Fin 4) × Unit) : ℂ :=
  if p.1 = (0, 1) then (1 : ℂ) / 2
  else if p.1 = (1, 0) then -((1 : ℂ) / 2)
  else if p.1 = (2, 3) then (1 : ℂ) / 2
  else if p.1 = (3, 2) then -((1 : ℂ) / 2)
  else 0

/-- The finite witness is integrable for the product counting measure. -/
theorem witnessPsi_integrable :
    Integrable (fun p : (Fin 4 × Fin 4) × Unit => Complex.normSq (witnessPsi p))
      ((Measure.count.prod Measure.count).prod Measure.count) := by
  apply Integrable.of_finite

/-- The product counting measure of a singleton is `1`. -/
lemma witness_product_count_singleton (x : (Fin 4 × Fin 4) × Unit) :
    (((Measure.count.prod Measure.count).prod Measure.count).real {x}) = 1 := by
  rcases x with ⟨⟨a, b⟩, u⟩
  rw [show {((a, b), u)} = ({a} ×ˢ {b}) ×ˢ {u} by simp]
  rw [MeasureTheory.measureReal_prod_prod, MeasureTheory.measureReal_prod_prod]
  simp

/-- The finite witness is L²-normalized. -/
theorem witnessPsi_normalized :
    (∫ p : (Fin 4 × Fin 4) × Unit, Complex.normSq (witnessPsi p)
      ∂((Measure.count.prod Measure.count).prod Measure.count)) = 1 := by
  rw [integral_fintype (Integrable.of_finite
    (μ := ((Measure.count.prod Measure.count).prod Measure.count)))]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, smul_eq_mul,
    witness_product_count_singleton, one_mul]
  simp [Fin.sum_univ_four, witnessPsi]
  norm_num

/-- The finite witness is antisymmetric under exchange of the two electron
coordinates. -/
theorem witnessPsi_antisymmetric : PairExchangeAntisymmetric witnessPsi := by
  intro x x' y
  fin_cases x <;> fin_cases x' <;> simp [witnessPsi]

/-- Concrete instance of the main trace-normalization theorem:
`∫∫ γ₂ = 2`. -/
theorem witnessPsi_pairDensity_trace :
    (∫ a : Fin 4 × Fin 4, pairDensity (Measure.count : Measure Unit) 2 witnessPsi a
      ∂((Measure.count : Measure (Fin 4)).prod Measure.count)) = (2 : ℝ) := by
  have h := pairDensity_trace
    (μ := (Measure.count : Measure (Fin 4))) (ν := (Measure.count : Measure Unit))
    (N := 2) (by norm_num) witnessPsi witnessPsi_integrable witnessPsi_normalized
  simpa using h

/-- The witness pair density is nonzero at `(0,1)`. -/
theorem witnessPsi_pairDensity_at_01 :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 1) : Fin 4 × Fin 4) =
      (1 : ℝ) / 2 := by
  simp [pairDensity, witnessPsi]

/-- The witness pair density vanishes at electron coalescence `(0,0)`. -/
theorem witnessPsi_pairDensity_at_00 :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 0) : Fin 4 × Fin 4) = 0 := by
  simp [pairDensity, witnessPsi]

/-- The witness pair density is not identically zero. -/
theorem witnessPsi_pairDensity_nonzero :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 1) : Fin 4 × Fin 4) ≠ 0 := by
  rw [witnessPsi_pairDensity_at_01]
  norm_num

/-- The antisymmetry theorem `pairDensity_diag_eq_zero_of_antisymm` applies to
the finite witness. -/
theorem witnessPsi_pairDensity_diag_zero (x : Fin 4) :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi (x, x) = 0 :=
  pairDensity_diag_eq_zero_of_antisymm (Measure.count : Measure Unit) 2 witnessPsi
    witnessPsi_antisymmetric x

/-! ## A nonorthonormal one-particle basis witness -/

/-- The scalar `2` as a unit of `ℂ`. -/
noncomputable def witnessUnit : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

/-- The standard orthonormal basis of the one-dimensional complex Euclidean
space. -/
noncomputable def stdBasis1 : Basis (Fin 1) ℂ (OneParticleSpace 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis

/-- The nonorthonormal basis `χ₀ = 2 e₀`. -/
noncomputable def witnessBasis : Basis (Fin 1) ℂ (OneParticleSpace 1) :=
  stdBasis1.unitsSMul (fun _ => witnessUnit)

/-- The concrete value `χ₀ = 2 e₀`. -/
lemma witnessBasis_apply_zero : witnessBasis 0 = (2 : ℂ) • stdBasis1 0 := by
  simp [witnessBasis, witnessUnit, Basis.unitsSMul_apply]

lemma stdBasis1_apply_zero :
    stdBasis1 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by
  simp [stdBasis1, EuclideanSpace.basisFun_apply]

/-- The overlap matrix of the witness basis has entry `4`. -/
lemma witness_overlap_00 : (overlap 1 witnessBasis) 0 0 = 4 := by
  unfold overlap
  rw [Matrix.gram_apply]
  rw [witnessBasis_apply_zero, stdBasis1_apply_zero]
  simp only [inner_smul_left, inner_smul_right]
  rw [EuclideanSpace.inner_single_left]
  simp
  norm_num [map_ofNat]

/-- The inverse overlap matrix has entry `1/4`. -/
lemma witness_overlapInv_00 : (overlapInv 1 witnessBasis) 0 0 = (1 : ℂ) / 4 := by
  have hA : (overlap 1 witnessBasis) = Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simpa using witness_overlap_00
  have hAB : (Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ))) *
      Matrix.of (fun (_ _ : Fin 1) => (1 : ℂ) / 4) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hinv : (Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ)))⁻¹ =
      Matrix.of (fun (_ _ : Fin 1) => (1 : ℂ) / 4) :=
    Matrix.inv_eq_right_inv hAB
  unfold overlapInv
  rw [hA, hinv]
  simp

/-- The dual basis vector of the witness basis is `(1/2) e₀`. -/
lemma witness_dualBasisVec_zero :
    dualBasisVec 1 witnessBasis 0 = ((1 : ℂ) / 2) • stdBasis1 0 := by
  rw [dualBasisVec_eq_sInv_sum]
  simp only [Fin.sum_univ_one]
  rw [witness_overlapInv_00, witnessBasis_apply_zero, stdBasis1_apply_zero]
  simp [smul_smul]
  norm_num

/-- The witness dual basis vector is biorthogonal to the witness basis. -/
lemma witness_dualBasisVec_biorth :
    ⟪dualBasisVec 1 witnessBasis 0, witnessBasis 0⟫_ℂ = 1 := by
  rw [dualBasisVec_biorth]
  simp

/-- The witness basis is not orthonormal: `‖χ₀‖² = 4`. -/
lemma witnessBasis_norm_sq : ⟪witnessBasis 0, witnessBasis 0⟫_ℂ = 4 := by
  have h := witness_overlap_00
  unfold overlap at h
  rw [Matrix.gram_apply] at h
  exact h

/-- The witness dual basis vector has norm squared `1/4`. -/
lemma witness_dualBasisVec_norm_sq :
    ⟪dualBasisVec 1 witnessBasis 0, dualBasisVec 1 witnessBasis 0⟫_ℂ =
      (1 : ℂ) / 4 := by
  rw [witness_dualBasisVec_zero]
  simp only [inner_smul_left, inner_smul_right]
  have h1 : ⟪stdBasis1 0, stdBasis1 0⟫_ℂ = 1 := by
    rw [stdBasis1_apply_zero, EuclideanSpace.inner_single_left]
    simp
  rw [h1]
  norm_num [map_ofNat]

/-- The product basis vector has norm squared `16`. -/
lemma witness_twoBasis_00_norm_sq :
    ⟪twoBasis 1 witnessBasis (0, 0), twoBasis 1 witnessBasis (0, 0)⟫_ℂ = 16 := by
  rw [twoBasis, Basis.tensorProduct_apply, TensorProduct.inner_tmul, witnessBasis_norm_sq]
  norm_num

/-- The dual product basis vector has norm squared `1/16`. -/
lemma witness_dualProductBasisVec_00_norm_sq :
    ⟪dualProductBasisVec 1 witnessBasis (0, 0),
      dualProductBasisVec 1 witnessBasis (0, 0)⟫_ℂ = (1 : ℂ) / 16 := by
  rw [dualProductBasisVec, TensorProduct.inner_tmul, witness_dualBasisVec_norm_sq]
  norm_num

/-- The dual product basis is biorthogonal to the product basis. -/
lemma witness_dualProductBasisVec_biorth :
    ⟪dualProductBasisVec 1 witnessBasis (0, 0),
      twoBasis 1 witnessBasis (0, 0)⟫_ℂ = 1 := by
  rw [dualProductBasisVec_biorth]
  simp

/-- The coefficient in the one-term contraction of the rank-one operator is
`256 = 16 · 16`. -/
lemma witness_contraction_coefficient :
    ⟪twoBasis 1 witnessBasis (0, 0),
      rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0))
        (twoBasis 1 witnessBasis (0, 0))⟫_ℂ = 256 := by
  rw [rankOne_apply, inner_smul_right, witness_twoBasis_00_norm_sq]
  norm_num

/-- Concrete instance of the finite-basis contraction theorem on the
one-dimensional nonorthonormal basis. -/
theorem witness_twoRDM_basis_expansion :
    rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0)) =
      (256 : ℂ) • rankOne (dualProductBasisVec 1 witnessBasis (0, 0))
        (dualProductBasisVec 1 witnessBasis (0, 0)) := by
  have h := twoRDM_basis_expansion 1 witnessBasis
    (rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0)))
  rw [← Finset.univ_product_univ, Finset.sum_product] at h
  simp only [Fintype.sum_unique] at h
  rw [Finset.sum_product] at h
  simp only [Fintype.sum_unique] at h
  simp only [Fin.default_eq_zero] at h
  rw [witness_contraction_coefficient] at h
  simpa using h

end

end RDM2


/- ===== verbatim copy: left `Proofs.lean` ===== -/
/-!
# Second-order reduced density matrix: proof entry point (TH-000257, RDM2)

The theorem statements and proofs are in `Statements.lean`; the concrete
finite-configuration and finite-basis witnesses are in `Proofs/Witness.lean`.
This module re-exports both.

中文摘要：本模块重新导出 `Statements.lean` 中的主定理及证明，以及
`Proofs/Witness.lean` 中的有限配置空间见证、非正交基见证与非平凡性检查。
-/


/- ===== verbatim copy: left `Theory.lean` ===== -/
/-!
# Second-order reduced density matrix (2-RDM) (TH-000257, RDM2)

This artifact formalizes the spin-free real-space 2-RDM of the theory card in
an abstract product configuration space `(X × X) × Y`, where the first factor
carries the two distinguished electron coordinates and `Y` represents the
remaining `N - 2` electrons.

The 2-RDM kernel is defined by integrating out the remaining coordinates,

`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',y) Ψ(r₁,r₂,y) dy`,

its diagonal is the pair density, and the first-order reduced density matrix
is the contraction over the second coordinate.  The main theorem
`RDM2.pairDensity_trace` proves the trace normalization

`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)`

from the L²-normalization of `Ψ`, using Fubini's theorem.  The auxiliary
theorems prove positivity of the pair density, the Pauli hole
`γ₂(r,r) = 0` for pair-exchange antisymmetric wavefunctions, exchange
symmetry and Hermiticity of the kernel, and the electron-number sum rule
`∫ γ₁(r,r) dr = N`.

For a finite, not necessarily orthonormal, one-particle basis `χ` of
`EuclideanSpace ℂ (Fin n)`, the module defines the overlap matrix `S`, the
dual basis `χ̃^μ` (by the Riesz representation of the algebraic dual basis,
equivalently the `S⁻¹`-combination), and the tensor-product bases
`χ_μ ⊗ χ_ν` and `χ̃^μ ⊗ χ̃^ν`.  The theorem
`RDM2.twoRDM_basis_expansion` proves the finite-basis contraction formula

`G = ∑_{μνλκ} ⟨χ_μ ⊗ χ_ν, G (χ_λ ⊗ χ_κ)⟩ |χ̃^μ ⊗ χ̃^ν⟩⟨χ̃^λ ⊗ χ̃^κ|`.

The artifact does not require the basis to be orthonormal or complete in the
full one-particle space; it works in the finite-dimensional span of the given
basis.  The linearly dependent case (pseudoinverse or removal of redundant
functions) is not formalized.  No numerical lengths or energies are assigned,
so the atomic-unit convention (`RDM2.atomicUnitsConvention`, bohr and
hartree) is recorded but not used in numerical evaluations.

中文摘要：本工件在抽象乘积配置空间 `(X × X) × Y` 上形式化无自旋实空间
二阶约化密度矩阵：通过对余下电子坐标积分定义 2-RDM 核，对角元为电子对
密度，一阶约化密度矩阵由对第二个坐标的收缩得到。主定理
`RDM2.pairDensity_trace` 由 L² 归一化与 Fubini 定理证明
`∫∫ γ₂ = N(N-1)`。辅助定理证明电子对密度非负、交换反对称波函数的
Pauli 空穴 `γ₂(r,r)=0`、核的交换对称性与 Hermite 性，以及
`∫ γ₁(r,r) dr = N`。对有限（不要求正交或完备的）单粒子基 `χ`，定义了
重叠矩阵 `S`、对偶基 `χ̃^μ` 与张量积基，并通过
`RDM2.twoRDM_basis_expansion` 证明有限基收缩公式。工件不处理线性相关基
（伪逆或删去冗余函数），也不赋予数值长度或能量；原子单位约定
（bohr 与 hartree）由 `RDM2.atomicUnitsConvention` 记录。
-/
