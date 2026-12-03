/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Definitions module.

  Theory Card (statement_en). Let $\\hat H$ be invariant under every operation of a finite
  point group, and let symmetry-adapted functions $\\chi_{\\mu}^{\\Gamma}$ transform as
  irreducible representation Γ. For $\\Gamma \\ne \\Gamma'$,
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\hat H | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$ and
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$. Consequently the
  generalized eigenvalue problem $H C = S C E$ has no matrix elements between different
  irreducible representations and can be solved separately within each block. A
  symmetry-adapted basis changes only the representation of the problem: with no further
  truncation, the complete set of eigenvalues and energies is unchanged.

  This file introduces:
  * a point-group action on a direct sum of symmetry blocks, given blockwise by irreducible
    representations `ρ s` (`pointGroupAction`), and the induced notion of an invariant
    operator (`IsPointGroupInvariant`);
  * the block component `blockComponent A s t` of an operator, i.e. the operator matrix
    element map from block `s` to block `t`;
  * the support predicate `SupportedIn s`;
  * the symmetry label of a symmetry-adapted basis function (`symmetryLabel`), the
    block-diagonality predicate `IsBlockDiagonal`, the block submatrix `blockSub`, and the
    generalized eigenpair predicate `IsGenEigenpair` for the pencil `(H, S)`;
  * the symmetry-adapted basis vector `adaptedBasisVec` and the matrix `matrixOfOperator`
    of an operator in that basis.

  The kernel interface `ChemLean.Kernel.Symmetry` (structures `SymmetryAction`,
  `SelectionRuleInterface`, definition `IsInvariantObservable`) is imported and instantiated
  in `Proofs/Group.lean` / `Statements.lean`.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Intertwining

set_option linter.unusedSectionVars false

namespace SYMBLK

open Matrix

/-! ## 1. Point-group action on a direct sum of symmetry blocks -/

section PointGroup

variable {k : Type*} [Field k]
variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]

/-- The action of a point-group operation `g` on the symmetry-decomposed orbital space
`Π s, V s`, acting blockwise through the irreducible representation `ρ s`. -/
noncomputable def pointGroupAction (ρ : ∀ s, Representation k G (V s)) (g : G) :
    (Π s, V s) →ₗ[k] (Π s, V s) where
  toFun x s := ρ s g (x s)
  map_add' x y := by
    ext s
    simp
  map_smul' a x := by
    ext s
    simp

@[simp] lemma pointGroupAction_apply (ρ : ∀ s, Representation k G (V s)) (g : G)
    (x : Π s, V s) :
    pointGroupAction ρ g x = fun s => ρ s g (x s) := rfl

/-- A point-group operation maps a vector supported on block `s` to a vector supported on the
same block, the block vector being transformed by the irreducible representation `ρ s`. -/
lemma pointGroupAction_single (ρ : ∀ s, Representation k G (V s)) (g : G) (s : σ)
    (v : V s) :
    pointGroupAction ρ g (LinearMap.single k V s v)
      = LinearMap.single k V s (ρ s g v) := by
  funext t
  by_cases h : t = s
  · subst h
    simp [pointGroupAction_apply]
  · simp [pointGroupAction_apply, Pi.single_eq_of_ne h]

/-- **Invariance of the Hamiltonian under the point group.** A linear operator `A` on the
orbital space is invariant when it commutes with every point-group operation. -/
def IsPointGroupInvariant (ρ : ∀ s, Representation k G (V s))
    (A : (Π s, V s) →ₗ[k] (Π s, V s)) : Prop :=
  ∀ g : G, A.comp (pointGroupAction ρ g) = (pointGroupAction ρ g).comp A

/-- The `(s,t)` block component of `A`: the `t`-component of `A` applied to a vector supported
on block `s`, as a linear map `V s →ₗ V t`. This map sends symmetry block `s` into symmetry
block `t` and is the operator-level matrix element between the two blocks. -/
noncomputable def blockComponent (A : (Π s, V s) →ₗ[k] (Π s, V s)) (s t : σ) :
    V s →ₗ[k] V t :=
  (LinearMap.proj t).comp (A.comp (LinearMap.single k V s))

lemma blockComponent_apply (A : (Π s, V s) →ₗ[k] (Π s, V s)) (s t : σ) (v : V s) :
    blockComponent A s t v = A (LinearMap.single k V s v) t := rfl

/-- A vector of the symmetry-decomposed orbital space is supported on the symmetry block `s`
when all its other components vanish. -/
def SupportedIn (s : σ) (x : Π s, V s) : Prop :=
  ∀ u : σ, u ≠ s → x u = 0

end PointGroup

/-! ## 2. Symmetry labels, block-diagonal matrices and the generalized eigenproblem -/

section Matrices

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The symmetry label (irreducible-representation label) of a symmetry-adapted basis function
`q : Σ s, κ s`. -/
def symmetryLabel {κ : σ → Type*} (q : (Σ s, κ s)) : σ :=
  q.1

/-- A matrix is **block diagonal** with respect to the symmetry-label map `b` when every entry
that couples two different irreducible representations vanishes. -/
def IsBlockDiagonal (b : ι → σ) (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, b i ≠ b j → M i j = 0

/-- The diagonal block of `M` belonging to the irreducible representation `s`, i.e. the
symmetry-reduced matrix of the secular problem restricted to that block. -/
def blockSub (b : ι → σ) (M : Matrix ι ι ℝ) (s : σ) :
    Matrix {i // b i = s} {i // b i = s} ℝ :=
  fun i j => M i.1 j.1

/-- A **generalized eigenpair** of the matrix pencil `(H, S)` is a nonzero coefficient vector
`c` with `H c = λ S c` (the finite-basis secular problem `H C = S C E`). -/
def IsGenEigenpair (H S : Matrix ι ι ℝ) (c : ι → ℝ) (μ : ℝ) : Prop :=
  H *ᵥ c = μ • (S *ᵥ c) ∧ c ≠ 0

end Matrices

/-! ## 3. Symmetry-adapted basis and the matrix of an operator -/

section AdaptedBasis

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]

/-- The symmetry-adapted basis vector labelled by `q : Σ s, κ s`: the local basis function
`q.2` inside symmetry block `q.1` and zero in all other blocks. -/
noncomputable def adaptedBasisVec (q : (Σ s, κ s)) : (Π s, κ s → ℝ) :=
  LinearMap.single ℝ (fun s => κ s → ℝ) q.1 (Pi.single q.2 1)

/-- The matrix of a linear operator `A` in the symmetry-adapted basis indexed by
`Σ s, κ s`, where block `s` carries the local basis `κ s`. Its entry `(p, q)` is the `p`
coordinate of the image of the `q`-th symmetry-adapted basis function. -/
noncomputable def matrixOfOperator
    (A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)) (p q : (Σ s, κ s)) : ℝ :=
  blockComponent A q.1 p.1 (Pi.single q.2 1) p.2

/-- The symmetry-adapted basis vector is the blockwise single-vector construction. -/
lemma adaptedBasisVec_eq_single (q : (Σ s, κ s)) :
    adaptedBasisVec q
      = LinearMap.single ℝ (fun s => κ s → ℝ) q.1 (Pi.single q.2 1) := rfl

/-- The matrix element `(p,q)` of `A` in the symmetry-adapted basis is the `p`-coordinate of
the image of the `q`-th symmetry-adapted basis vector. -/
lemma matrixOfOperator_apply
    (A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)) (p q : (Σ s, κ s)) :
    matrixOfOperator A p q = A (adaptedBasisVec q) p.1 p.2 := rfl

end AdaptedBasis

end SYMBLK
