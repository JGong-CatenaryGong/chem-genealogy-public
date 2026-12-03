/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proofs module: the group-theoretic selection rule.

  Main content: if the symmetry blocks carry pairwise inequivalent irreducible
  representations of a finite point group and an operator `A` is invariant under every
  point-group operation, then the `(s,t)` block component of `A` with `s ≠ t` vanishes
  (Schur's lemma), hence `A` has no matrix elements between different irreducible
  representations.

  The argument uses the Mathlib representation-theory API
  (`Representation.IntertwiningMap`, `Representation.IsIrreducible`) and the field-generic
  form of Schur's lemma `Representation.IsIrreducible.bijective_or_eq_zero` together with
  the instance `Subsingleton (IntertwiningMap ρ σ)` for inequivalent irreducible `ρ, σ`.
-/
import Definitions

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace SYMBLK

open Matrix

section PointGroup

variable {k : Type*} [Field k]
variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]

/-- The `(s,t)` block of an invariant operator intertwines the two irreducible
representations: it commutes with the point-group action. -/
theorem blockComponent_intertwines (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A) (s t : σ) :
    ∀ g : G, (blockComponent A s t).comp (ρ s g) = (ρ t g).comp (blockComponent A s t) := by
  intro g
  ext v
  have h := LinearMap.congr_fun (hA g) (LinearMap.single k V s v)
  simp only [LinearMap.comp_apply] at h
  rw [pointGroupAction_single] at h
  show A (LinearMap.single k V s ((ρ s g) v)) t = (ρ t g) (A (LinearMap.single k V s v) t)
  rw [h]
  rfl

/-- **Schur's lemma for symmetry-adapted blocks.** If two blocks carry inequivalent
irreducible representations, every intertwining map between them is zero; in particular the
`(s,t)` block component of a point-group invariant operator vanishes. -/
theorem blockComponent_eq_zero (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A) (s t : σ)
    [Representation.IsIrreducible (ρ s)] [Representation.IsIrreducible (ρ t)]
    (hineq : ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    blockComponent A s t = 0 := by
  haveI : IsEmpty ((ρ s).Equiv (ρ t)) := not_nonempty_iff.mp hineq
  haveI : Subsingleton (Representation.IntertwiningMap (ρ s) (ρ t)) := inferInstance
  have hf : (Representation.IntertwiningMap.mk (blockComponent A s t)
      (blockComponent_intertwines ρ hA s t) :
      Representation.IntertwiningMap (ρ s) (ρ t)) = 0 := Subsingleton.elim _ _
  have hfun : (blockComponent A s t : V s → V t) = 0 := by
    have hcoe := congrArg
      (fun f : Representation.IntertwiningMap (ρ s) (ρ t) => (f : V s → V t)) hf
    simpa using hcoe
  exact LinearMap.ext fun v => by simpa using congrFun hfun v

/-- **Selection rule (operator form).** An invariant operator has no matrix elements between
inequivalent irreducible representations: the image of any vector supported on block `s` has
zero component in every other block `t ≠ s`. -/
theorem crossBlock_eq_zero (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {s t : σ} (hst : t ≠ s) (x : Π s, V s) (hx : SupportedIn s x) :
    A x t = 0 := by
  haveI := hirr s
  haveI := hirr t
  haveI : IsEmpty ((ρ s).Equiv (ρ t)) := not_nonempty_iff.mp (hineq s t hst.symm)
  have hzero := blockComponent_eq_zero ρ hA s t (hineq s t hst.symm)
  have hx' : x = LinearMap.single k V s (x s) := by
    funext u
    by_cases h : u = s
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h, hx u h]
  rw [hx']
  have hcomp : blockComponent A s t (x s) = 0 := by
    rw [hzero]
    rfl
  simpa [blockComponent_apply] using hcomp

/-- **Block preservation.** An invariant operator maps every symmetry block into itself:
the component of `A x` in a different block vanishes whenever `x` is supported on block `s`.
This is the operator-level statement that the Hamiltonian is block diagonal in a
symmetry-adapted basis. -/
theorem equivariant_preserves_block (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {s : σ} (x : Π s, V s) (hx : SupportedIn s x) :
    ∀ t : σ, t ≠ s → A x t = 0 :=
  fun t hst => crossBlock_eq_zero ρ hA hirr hineq hst x hx

end PointGroup

end SYMBLK
