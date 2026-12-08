/-
  ChemRelation — Definitions.

  Relation probe between

  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (`SYMBLK`, 对称性匹配基的分块对角化), left endpoint, and
  * TH-000081 v3 "Alternant-Hydrocarbon Orbital Pairing Theorem"
    (`ALTPT`, 交替烃轨道配对定理), right endpoint.

  Relation kind: `conditionalComposition` (alternant pairing as a symmetry-adapted
  block statement).

  This module fixes the candidate space, the symbol mapping and the explicit
  bridge premises:

  * `BasisChangeInvarianceOn` — bridge premise BP1: the left endpoint's
    basis-change invariance of the generalized spectrum (`SYMBLK.basis_change_spectrum_invariant`),
    kept as an explicit hypothesis of the main declaration;
  * `oddPart`, `evenPart` — symbol mapping: the Hückel Hamiltonian with the site
    energy subtracted, $K = \hat H - \alpha\mathbf{1}$ (odd with respect to the
    bipartition: it only connects the two sublattices), and its square $K^2$
    (even: it preserves each sublattice);
  * `RightPairingStatement` — the statement of the right endpoint's primary
    declaration `ALTPT.alternant_orbital_pairing`;
  * `BridgePremises` — the bundle of bridge premises of the main declaration;
  * `AltGroup`, `altChar`, `altRep`, `Sublattice`, `blockOp` — the alternating
    $\mathbb{Z}_2$ action on the orbital space, by which the bipartition of the
    alternant framework is read as a symmetry grading of the left endpoint's
    point-group formalism.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix

/-! ## Candidate space and symbol mapping -/

section Setup
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bridge premise BP1 (statement of the left endpoint).** Basis-change invariance of
the generalized spectrum on an index type `ι`: for an invertible change of basis `T`
(inverse `T'`), the generalized eigenpairs of the congruent pencil `(Tᵀ H T, Tᵀ S T)`
are exactly those of `(H, S)`, transported by `c ↦ T c`. This is the statement of the
left endpoint's `SYMBLK.basis_change_spectrum_invariant`; it is kept as an explicit
hypothesis of the main declaration so that the dependence of the pairing theorem on the
left theory is visible. -/
def BasisChangeInvarianceOn (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ {H S T T' : Matrix ι ι ℝ}, T * T' = 1 → T' * T = 1 → ∀ (c : ι → ℝ) (μ : ℝ),
    SYMBLK.IsGenEigenpair (Tᵀ * H * T) (Tᵀ * S * T) c μ ↔
      SYMBLK.IsGenEigenpair H S (T *ᵥ c) μ

/-- **Symbol mapping.** The odd part of the Hückel Hamiltonian: $K=\hat H-\alpha\mathbf{1}$.
With respect to the bipartition A | B of the alternant framework it is *odd*: it has
no matrix elements inside one sublattice and couples A with B only. -/
def oddPart (F : ALTPT.AlternantFramework V) (α β : ℝ) : Matrix V V ℝ :=
  ALTPT.huckelMatrix F α β - α • (1 : Matrix V V ℝ)

/-- **Symbol mapping.** The even part: the square $K^2$ of the odd part. It is *even*: it
commutes with the bipartition sign matrix and is block diagonal with respect to the
sublattice label. -/
def evenPart (F : ALTPT.AlternantFramework V) (α β : ℝ) : Matrix V V ℝ :=
  oddPart F α β * oddPart F α β

/-- **Symbol mapping.** The statement of the right endpoint's primary declaration
`ALTPT.alternant_orbital_pairing`: the sign rule on the two sublattices maps a solution
of the orbital equation at $E=\alpha+\lambda\beta$ to a solution at
$E'=\alpha-\lambda\beta$. -/
def RightPairingStatement (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (F : ALTPT.AlternantFramework V) (α β lam : ℝ) (c c' : V → ℝ),
    (∀ r : V, c' r = if F.side r = true then c r else -c r) →
    ALTPT.huckelMatrix F α β *ᵥ c = (α + lam * β) • c →
      ALTPT.huckelMatrix F α β *ᵥ c' = (α - lam * β) • c'

/-- **Bridge premises of the relation**, kept as explicit hypotheses of the main
declaration `ChemRelation.Result`.

  * BP1 `basisChangeInvariance`: the left endpoint's basis-change invariance of the
    generalized spectrum on the atom index type.
  * BP2 `signMatrix_symmetric`, `signMatrix_involution`: the bipartition sign matrix `D`
    is a symmetric involutive change of basis.
  * BP3 `reflection`: conjugating the Hückel matrix by `D` reflects it about the site
    energy, $D\hat H D = 2\alpha\mathbf{1}-\hat H$. -/
structure BridgePremises (F : ALTPT.AlternantFramework V) (α β : ℝ) : Prop where
  /-- BP1: basis-change invariance of the generalized spectrum on the atom index type. -/
  basisChangeInvariance : BasisChangeInvarianceOn V
  /-- BP2: the sign matrix is symmetric. -/
  signMatrix_symmetric : (ALTPT.signMatrix F)ᵀ = ALTPT.signMatrix F
  /-- BP2: the sign matrix is an involution. -/
  signMatrix_involution : ALTPT.signMatrix F * ALTPT.signMatrix F = 1
  /-- BP3: conjugation by the sign matrix reflects the Hückel matrix about `α`. -/
  reflection : (ALTPT.signMatrix F)ᵀ * ALTPT.huckelMatrix F α β * ALTPT.signMatrix F =
    (2 * α) • (1 : Matrix V V ℝ) - ALTPT.huckelMatrix F α β

end Setup

/-! ## The alternating $\mathbb{Z}_2$ action of the bipartition -/

section Alternating
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-element group: the identity and the alternating (sublattice-exchange)
operation. -/
inductive AltGroup
  | id
  | flip
  deriving DecidableEq, Repr

namespace AltGroup

instance : Fintype AltGroup where
  elems := {AltGroup.id, AltGroup.flip}
  complete := by intro x; cases x <;> simp

instance : One AltGroup := ⟨AltGroup.id⟩
instance : Inv AltGroup := ⟨fun x => x⟩
instance : Mul AltGroup where
  mul x y :=
    match x, y with
    | AltGroup.id, y => y
    | x, AltGroup.id => x
    | AltGroup.flip, AltGroup.flip => AltGroup.id

instance : Group AltGroup where
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  inv_mul_cancel := by intro x; cases x <;> rfl

/-- Every element is its own inverse. -/
@[simp] lemma inv_eq_self (g : AltGroup) : g⁻¹ = g := by cases g <;> rfl

end AltGroup

/-- The sublattice `s` of an alternant framework (`true` = subset A, `false` = subset B):
the symmetry block of the alternating grading. -/
abbrev Sublattice (F : ALTPT.AlternantFramework V) (s : Bool) := {i : V // F.side i = s}

/-- Character of the alternating action on the sublattice `s`: the trivial character on A
and the sign character on B. -/
def altChar (s : Bool) (g : AltGroup) : ℝ :=
  match s with
  | true => 1
  | false => match g with
    | AltGroup.id => 1
    | AltGroup.flip => -1

/-- The alternating action of `AltGroup` on the sublattice `s`: `χ_s(g) • id`. It is the
action of the left endpoint's point-group formalism for which the bipartition sign matrix
is the nontrivial element. -/
noncomputable def altRep (F : ALTPT.AlternantFramework V) (s : Bool) :
    Representation ℝ AltGroup (Sublattice F s → ℝ) where
  toFun g := (altChar s g) • LinearMap.id
  map_one' := by
    ext x i
    cases s <;> simp [altChar]
  map_mul' := by
    intro g h
    ext x i
    cases s <;> cases g <;> cases h <;> simp [altChar]

/-- The operator on the sublattice blocks induced by an atom-indexed matrix `M`: the
matrix of this operator in the left endpoint's symmetry-adapted basis is `M` itself. -/
noncomputable def blockOp (F : ALTPT.AlternantFramework V) (M : Matrix V V ℝ) :
    (∀ s, Sublattice F s → ℝ) →ₗ[ℝ] (∀ s, Sublattice F s → ℝ) where
  toFun x s i := ∑ j : V, M i.1 j * x (F.side j) ⟨j, rfl⟩
  map_add' x y := by
    funext s i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' a x := by
    funext s i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end Alternating

end ChemRelation
