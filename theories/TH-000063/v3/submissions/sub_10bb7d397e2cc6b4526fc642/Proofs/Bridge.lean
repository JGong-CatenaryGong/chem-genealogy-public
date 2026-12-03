/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proofs module: bridge from the group-theoretic selection rule to matrix structure.

  * `matrixOfOperator_blockDiagonal` — if the symmetry blocks `κ s` carry pairwise
    inequivalent irreducible representations of the point group and the operator `A` is
    invariant, then the matrix of `A` in the symmetry-adapted basis is block diagonal: it has
    no matrix elements between different irreducible representations.
  * `pointGroupMulAction`, `pointGroupSymmetryAction` — the point-group action packaged
    through the shared kernel interface `ChemLean.Kernel.SymmetryAction`.
  * `selectionRuleInterfaceOf` — the selection rule as an instance of the shared kernel
    interface `ChemLean.Kernel.SelectionRuleInterface`.
-/
import Definitions
import Proofs.Group

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace SYMBLK

open Matrix

/-! ## The matrix of an invariant operator is block diagonal -/

section MatrixBridge

variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]

/-- **Block diagonalization of an invariant operator.** If the symmetry blocks carry
pairwise inequivalent irreducible representations and `A` is invariant under the point group,
then the matrix of `A` in the symmetry-adapted basis has no entries between different
irreducible representations: it is block diagonal with respect to the symmetry label. -/
theorem matrixOfOperator_blockDiagonal
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    {A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)}
    (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    IsBlockDiagonal (fun q : (Σ s, κ s) => q.1) (matrixOfOperator A) := by
  intro p q hpq
  have hne : q.1 ≠ p.1 := fun h => hpq h.symm
  haveI := hirr q.1
  haveI := hirr p.1
  have hzero : blockComponent A q.1 p.1 = 0 :=
    blockComponent_eq_zero ρ hA q.1 p.1 (hineq q.1 p.1 hne)
  show matrixOfOperator A p q = 0
  simp only [matrixOfOperator]
  rw [hzero]
  rfl

/-! ## Kernel interfaces -/

/-- The point-group action on the symmetry-decomposed orbital space, packaged as the
`MulAction` used by the kernel's `SymmetryAction` interface. -/
noncomputable def pointGroupMulAction (ρ : ∀ s, Representation ℝ G (κ s → ℝ)) :
    MulAction G (Π s, κ s → ℝ) where
  smul g x := pointGroupAction ρ g x
  one_smul x := by
    funext s
    show ρ s 1 (x s) = x s
    rw [map_one]
    rfl
  mul_smul g h x := by
    funext s
    show ρ s (g * h) (x s) = ρ s g (ρ s h (x s))
    rw [map_mul]
    rfl

/-- The point-group action packaged through the shared kernel interface
`ChemLean.Kernel.SymmetryAction`. The `MulAction` instance is passed explicitly; it is
normally instantiated with `pointGroupMulAction ρ`. -/
noncomputable def pointGroupSymmetryAction (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (inst : MulAction G (Π s, κ s → ℝ)) :
    @ChemLean.Kernel.SymmetryAction G (Π s, κ s → ℝ) _ inst :=
  ⟨"finite point group acting on symmetry-adapted orbital blocks"⟩

/-- **Selection rule as a kernel interface.** The symmetry selection rule is an instance of
the shared kernel structure `ChemLean.Kernel.SelectionRuleInterface`: matrix elements of an
invariant operator between states of different symmetry label are forbidden and vanish. -/
noncomputable def selectionRuleInterfaceOf
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    {A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)}
    (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    ChemLean.Kernel.SelectionRuleInterface (Σ s, κ s) where
  matrixElement := matrixOfOperator A
  forbidden p q := p.1 ≠ q.1
  vanishes_of_forbidden p q h := matrixOfOperator_blockDiagonal ρ hA hirr hineq p q h

end MatrixBridge

end SYMBLK
