/-
Copyright (c) 2026 ChemLean contributors.
Released under Apache 2.0 license.

# Molecular point groups and complex matrix representations

This file fixes the vocabulary of theory `TH-000176` (Molecular Point Groups and
Irreducible-Representation Orthogonality):

* `MatrixRep G d` — a complex matrix representation `ρ : G → GL(d, ℂ)` written as a monoid
  homomorphism `G →* Matrix (Fin d) (Fin d) ℂ`, so that `ρ (g * h) = ρ g * ρ h` holds by
  `map_mul`;
* `IsUnitaryRep ρ` — every matrix `ρ g` is unitary;
* `IsIrreducible ρ` — the representation space `Fin d → ℂ` is nontrivial and has no proper
  nonzero `ρ`-invariant subspace;
* `charFun ρ` — the character `χ_ρ (g) = tr ρ(g)`;
* `MolecularPointGroup G` — a finite group of orthogonal `3 × 3` operations sharing one fixed
  origin together with a nuclear framework that the operations leave pointwise fixed;
* `avgOp ρ σ A` — the group-averaged operator `∑ g, σ g * A * (ρ g)ᴴ` used in the proof of the
  great orthogonality theorem.

All statements are purely about finite groups and finite-dimensional complex matrices; the
geometric point-group data only records the molecular setting and is used in
`Statements.lean` to instantiate the group-theoretic results.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Monoid

namespace PointGroup

open Matrix

/-! ## Matrix representations -/

/-- A finite-dimensional complex matrix representation of a group, i.e. a multiplicative map
`G → Matrix (Fin d) (Fin d) ℂ`.  Multiplicativity `ρ (g * h) = ρ g * ρ h` is `map_mul`. -/
abbrev MatrixRep (G : Type) [Group G] (d : ℕ) : Type :=
  G →* Matrix (Fin d) (Fin d) ℂ

variable {G : Type} [Group G]

/-- A matrix representation is unitary when every matrix `ρ g` satisfies `ρ g * (ρ g)ᴴ = 1`. -/
def IsUnitaryRep {d : ℕ} (ρ : MatrixRep G d) : Prop :=
  ∀ g : G, ρ g * star (ρ g) = 1

/-- A subspace of the representation space is invariant under the representation. -/
def IsInvariantSubspace {d : ℕ} (ρ : MatrixRep G d) (W : Submodule ℂ (Fin d → ℂ)) : Prop :=
  ∀ (g : G) (v : Fin d → ℂ), v ∈ W → (ρ g).mulVec v ∈ W

/-- Irreducibility of a matrix representation: the representation space is nontrivial and the
only invariant subspaces are `⊥` and `⊤`. -/
def IsIrreducible {d : ℕ} (ρ : MatrixRep G d) : Prop :=
  Nontrivial (Fin d → ℂ) ∧
    ∀ W : Submodule ℂ (Fin d → ℂ), IsInvariantSubspace ρ W → W = ⊥ ∨ W = ⊤

/-- The character `χ_ρ (g) = tr ρ(g)` of a matrix representation. -/
def charFun {d : ℕ} (ρ : MatrixRep G d) (g : G) : ℂ :=
  (ρ g).trace

/-- Two matrix representations are equivalent when they are intertwined by an invertible matrix. -/
def IsEquivalent {d e : ℕ} (ρ : MatrixRep G d) (σ : MatrixRep G e) : Prop :=
  ∃ (T : Matrix (Fin e) (Fin d) ℂ) (S : Matrix (Fin d) (Fin e) ℂ),
    (∀ g : G, σ g * T = T * ρ g) ∧ S * T = 1 ∧ T * S = 1

/-- The group average of a linear map `A` between two matrix representations,
`A ↦ ∑ g, σ g * A * (ρ g)ᴴ`.  For unitary irreducible `ρ` and `σ` this is the standard
projection onto the space of intertwiners. -/
noncomputable def avgOp {d e : ℕ} [Fintype G] (ρ : MatrixRep G d) (σ : MatrixRep G e)
    (A : Matrix (Fin e) (Fin d) ℂ) : Matrix (Fin e) (Fin d) ℂ :=
  ∑ g : G, (σ g * A) * star (ρ g)

/-! ## Elementary lemmas -/

/-- In a unitary representation the inverse of `ρ g` is its conjugate transpose. -/
theorem star_eq_inv {d : ℕ} {ρ : MatrixRep G d} (hρ : IsUnitaryRep ρ) (g : G) :
    star (ρ g) = ρ g⁻¹ := by
  have h1 : ρ g * star (ρ g) = 1 := hρ g
  have h2 : ρ g * ρ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have h3 : ρ g⁻¹ * ρ g = 1 := (mul_eq_one_comm (M := Matrix (Fin d) (Fin d) ℂ)).mp h2
  calc star (ρ g) = 1 * star (ρ g) := (one_mul _).symm
    _ = (ρ g⁻¹ * ρ g) * star (ρ g) := by rw [h3]
    _ = ρ g⁻¹ * (ρ g * star (ρ g)) := by rw [mul_assoc]
    _ = ρ g⁻¹ * 1 := by rw [h1]
    _ = ρ g⁻¹ := mul_one _

/-- The character of the identity is the dimension of the representation. -/
theorem charFun_one {d : ℕ} (ρ : MatrixRep G d) : charFun ρ (1 : G) = (d : ℂ) := by
  simp [charFun, map_one, Matrix.trace_one, Fintype.card_fin]

/-- Characters are constant on conjugacy classes. -/
theorem charFun_conj {d : ℕ} (ρ : MatrixRep G d) (g h : G) :
    charFun ρ (h * g * h⁻¹) = charFun ρ g := by
  have h1 : ρ (h * g * h⁻¹) = ρ h * ρ g * ρ (h⁻¹) := by rw [map_mul, map_mul]
  have h2 : ρ (h⁻¹) * ρ h = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [charFun, h1]
  calc (ρ h * ρ g * ρ (h⁻¹)).trace = ((ρ g * ρ (h⁻¹)) * ρ h).trace := by
        rw [mul_assoc, Matrix.trace_mul_comm (ρ h) (ρ g * ρ (h⁻¹))]
    _ = (ρ g).trace := by rw [mul_assoc, h2, mul_one]

/-- The identity element of the group is represented by the identity matrix, hence the associated
linear map is the identity. -/
@[simp] theorem mulVec_one_apply {d : ℕ} (v : Fin d → ℂ) : (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = v :=
  Matrix.one_mulVec v

/-! ## Molecular point groups -/

/-- Data of a molecular point group: a finite group `G` of orthogonal `3 × 3` real matrices
(faithful, sharing the fixed origin) together with a nuclear framework that every operation
leaves pointwise fixed.  The framework is recorded as `nuclei` points of `ℝ³`, each of which is a
nonzero position vector, so that the shared origin is meaningful. -/
structure MolecularPointGroup (G : Type) [Group G] [Fintype G] where
  /-- The orthogonal matrix implementing a point operation. -/
  op : G →* Matrix (Fin 3) (Fin 3) ℝ
  /-- Every point operation is orthogonal. -/
  op_orthogonal : ∀ g : G, (op g)ᵀ * op g = 1
  /-- Distinct group elements act by distinct matrices (the action is faithful). -/
  op_faithful : Function.Injective op
  /-- Number of nuclei in the framework. -/
  nuclei : ℕ
  /-- Positions of the nuclei, measured from the common origin. -/
  framework : Fin nuclei → (Fin 3 → ℝ)
  /-- Every point operation fixes the nuclear framework pointwise. -/
  framework_fixed : ∀ (g : G) (i : Fin nuclei), (op g).mulVec (framework i) = framework i
  /-- No nucleus sits at the common origin. -/
  framework_ne_zero : ∀ i : Fin nuclei, framework i ≠ 0

namespace MolecularPointGroup

variable {G : Type} [Group G] [Fintype G] (P : PointGroup.MolecularPointGroup G)

/-- The point group acts on nuclear configurations by rotating every nucleus about the common
origin. -/
def smulConfig (g : G) (X : Fin P.nuclei → Fin 3 → ℝ) : Fin P.nuclei → Fin 3 → ℝ :=
  fun i => (P.op g).mulVec (X i)

@[simp] theorem smulConfig_apply (g : G) (X : Fin P.nuclei → Fin 3 → ℝ) (i : Fin P.nuclei) :
    P.smulConfig g X i = (P.op g).mulVec (X i) := rfl

theorem smulConfig_one (X : Fin P.nuclei → Fin 3 → ℝ) : P.smulConfig 1 X = X := by
  funext i
  simp [smulConfig]

theorem smulConfig_mul (g h : G) (X : Fin P.nuclei → Fin 3 → ℝ) :
    P.smulConfig (g * h) X = P.smulConfig g (P.smulConfig h X) := by
  funext i
  simp only [smulConfig_apply, map_mul, Matrix.mulVec_mulVec]

/-- The action of the point group on nuclear configurations, packaged as a `MulAction`. -/
def configAction : MulAction G (Fin P.nuclei → Fin 3 → ℝ) where
  smul := P.smulConfig
  one_smul := P.smulConfig_one
  mul_smul := P.smulConfig_mul

/-- The molecular framework is a fixed point of the point-group action. -/
theorem framework_fixed_point (g : G) :
    P.smulConfig g P.framework = P.framework := by
  funext i
  exact P.framework_fixed g i

/-- The kernel-level `SymmetryAction` attached to a molecular point group. -/
def symmetryAction :
    @ChemLean.Kernel.SymmetryAction G (Fin P.nuclei → Fin 3 → ℝ) _ P.configAction :=
  @ChemLean.Kernel.SymmetryAction.mk G (Fin P.nuclei → Fin 3 → ℝ) _ P.configAction
    "molecular point group acting on nuclear configurations"

/-- An energy function on nuclear configurations is point-group invariant when it is constant on
every orbit of the point-group action. -/
def IsInvariantEnergy (E : (Fin P.nuclei → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (g : G) (X : Fin P.nuclei → Fin 3 → ℝ), E (P.smulConfig g X) = E X

/-- Point-group invariance is exactly invariance in the sense of the ChemLean kernel module
`ChemLean.Kernel.IsInvariantObservable`. -/
theorem isInvariantEnergy_iff_kernel (E : (Fin P.nuclei → Fin 3 → ℝ) → ℝ) :
    P.IsInvariantEnergy E ↔
      @ChemLean.Kernel.IsInvariantObservable G (Fin P.nuclei → Fin 3 → ℝ) _ P.configAction E := by
  rfl

/-- A point-group invariant energy function is constant along the orbit of the framework. -/
theorem invariantEnergy_framework {E : (Fin P.nuclei → Fin 3 → ℝ) → ℝ}
    (hE : P.IsInvariantEnergy E) (g : G) : E (P.smulConfig g P.framework) = E P.framework :=
  hE g P.framework

end MolecularPointGroup

end PointGroup
