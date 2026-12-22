import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Wick's theorem for finitely many fermionic modes: definitions

This file sets up the algebraic language used in the rest of the artifact.
It is independent of the ChemLean kernel modules; the fermionic CAR interface is
not part of `kernel-1.0.0` (see `report.json`).  The main abstract object is a
complex algebra `A` with creation and annihilation generators satisfying the
canonical anticommutation relations, together with the combinatorics of normal
ordering, contractions and partial matchings.
-/

namespace WICK

/-- A fermionic generator: either the annihilation operator `a_i` or the
creation operator `a_i†` of a mode `i`. -/
inductive Gen (ι : Type*) where
  | ann (i : ι)
  | cre (i : ι)
  deriving DecidableEq, Repr

namespace Gen

variable {ι : Type*}

/-- `true` for a creation operator, `false` for an annihilation operator. -/
def isCre : Gen ι → Bool
  | .cre _ => true
  | .ann _ => false

/-- `true` for an annihilation operator, `false` for a creation operator. -/
def isAnn : Gen ι → Bool
  | .ann _ => true
  | .cre _ => false

@[simp] lemma isCre_cre (i : ι) : (Gen.cre i).isCre = true := rfl
@[simp] lemma isCre_ann (i : ι) : (Gen.ann i).isCre = false := rfl
@[simp] lemma isAnn_cre (i : ι) : (Gen.cre i).isAnn = false := rfl
@[simp] lemma isAnn_ann (i : ι) : (Gen.ann i).isAnn = true := rfl

end Gen

/-- The dimensionless Kronecker delta, as a complex number. -/
noncomputable def kronDelta {ι : Type*} [DecidableEq ι] (i j : ι) : ℂ :=
  if i = j then 1 else 0

/-- The canonical anticommutation relations (CAR) for a finite family of
fermionic modes represented by a complex algebra `A`. -/
class FermionCAR (ι : Type*) [DecidableEq ι] (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- Annihilation operator of mode `i`. -/
  ann : ι → A
  /-- Creation operator of mode `i`. -/
  cre : ι → A
  /-- `{a_i, a_j} = 0`. -/
  ann_ann : ∀ i j : ι, ann i * ann j + ann j * ann i = 0
  /-- `{a_i†, a_j†} = 0`. -/
  cre_cre : ∀ i j : ι, cre i * cre j + cre j * cre i = 0
  /-- `{a_i, a_j†} = δ_{ij} I`. -/
  ann_cre : ∀ i j : ι, ann i * cre j + cre j * ann i = algebraMap ℂ A (kronDelta i j)

/-- A linear vacuum expectation functional on a CAR algebra.  The two
annihilation properties are the algebraic form of `a_i |0⟩ = 0` together with
the adjointness of the bra `⟨0|`; `expect_one` is `⟨0|0⟩ = 1`. -/
class FermionVacuum (ι : Type*) [DecidableEq ι] (A : Type*) [Ring A] [Algebra ℂ A]
    [FermionCAR ι A] where
  expect : A →ₗ[ℂ] ℂ
  expect_one : expect 1 = 1
  /-- `⟨0| X a_i |0⟩ = 0`. -/
  expect_mul_ann : ∀ (i : ι) (X : A), expect (X * (FermionCAR.ann i)) = 0
  /-- `⟨0| a_i† X |0⟩ = 0`. -/
  expect_cre_mul : ∀ (i : ι) (X : A), expect ((FermionCAR.cre i) * X) = 0

variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

/-- The algebra element of a single fermionic generator. -/
noncomputable def genOp : Gen ι → A
  | .ann i => FermionCAR.ann (ι := ι) (A := A) i
  | .cre i => FermionCAR.cre (ι := ι) (A := A) i

@[simp] lemma genOp_ann (i : ι) :
    genOp (A := A) (.ann i) = FermionCAR.ann (ι := ι) (A := A) i := rfl
@[simp] lemma genOp_cre (i : ι) :
    genOp (A := A) (.cre i) = FermionCAR.cre (ι := ι) (A := A) i := rfl

/-- The operator product attached to a word of generators, in the order of the
list: `wordOp [A₁, …, Aₙ] = A₁ * ⋯ * Aₙ`. -/
noncomputable def wordOp : List (Gen ι) → A
  | [] => 1
  | g :: l => genOp g * wordOp l

@[simp] lemma wordOp_nil : wordOp (ι := ι) (A := A) [] = 1 := rfl
@[simp] lemma wordOp_cons (g : Gen ι) (l : List (Gen ι)) :
    wordOp (ι := ι) (A := A) (g :: l) = genOp g * wordOp l := rfl

lemma wordOp_append (l₁ l₂ : List (Gen ι)) :
    wordOp (ι := ι) (A := A) (l₁ ++ l₂) = wordOp (ι := ι) (A := A) l₁ * wordOp (ι := ι) (A := A) l₂ := by
  induction l₁ with
  | nil => simp [wordOp]
  | cons g l ih => simp [ih, mul_assoc]

/-- The number of fermionic inversions in a word: pairs `(a, c)` where the
annihilation operator `a` occurs before the creation operator `c`. -/
noncomputable def invCount : List (Gen ι) → ℕ
  | [] => 0
  | g :: l => invCount l + (if g.isAnn then (l.filter (fun h => h.isCre)).length else 0)

/-- The sign of the permutation that moves all creation operators of a word to
the left, preserving the relative order within creators and within
annihilators. -/
noncomputable def normalSign (w : List (Gen ι)) : ℂ :=
  (-1 : ℂ) ^ invCount w

/-- The normal-ordered word: all creation operators first, then all
annihilation operators, preserving the relative order inside each block. -/
noncomputable def normalWord (w : List (Gen ι)) : List (Gen ι) :=
  w.filter (fun g => g.isCre) ++ w.filter (fun g => g.isAnn)

/-- The normal-ordered product of a word, including the fermionic permutation
sign. -/
noncomputable def normalOrderedProduct (w : List (Gen ι)) : A :=
  algebraMap ℂ A (normalSign w) * wordOp (normalWord w)

/-- The scalar contraction of two fermionic generators.  It is the value of
`A_i A_j - :A_i A_j:` in the CAR algebra; equivalently, the vacuum expectation
`⟨0| A_i A_j |0⟩`.  It is nonzero only for an annihilation operator followed by
a creation operator of the same mode. -/
noncomputable def contraction : Gen ι → Gen ι → ℂ
  | .ann i, .cre j => kronDelta i j
  | _, _ => 0

@[simp] lemma contraction_ann_cre (i j : ι) :
    contraction (Gen.ann i) (Gen.cre j) = kronDelta i j := rfl
@[simp] lemma contraction_cre_ann (i j : ι) :
    contraction (Gen.cre i) (Gen.ann j) = 0 := rfl
@[simp] lemma contraction_ann_ann (i j : ι) :
    contraction (Gen.ann i) (Gen.ann j) = 0 := rfl
@[simp] lemma contraction_cre_cre (i j : ι) :
    contraction (Gen.cre i) (Gen.cre j) = 0 := rfl

@[simp] lemma normalOrderedProduct_nil :
    normalOrderedProduct (ι := ι) (A := A) [] = 1 := by
  simp [normalOrderedProduct, normalSign, invCount, wordOp, normalWord]

/-- The two-operator Wick identity in the basic form `A_i A_j = :A_i A_j: + C(A_i A_j)`. -/
lemma wordOp_pair_eq (g h : Gen ι) :
    wordOp (A := A) [g, h] =
      normalOrderedProduct [g, h] + algebraMap ℂ A (contraction g h) := by
  cases g with
  | ann i =>
    cases h with
    | ann j =>
      simp [wordOp, genOp, normalOrderedProduct, normalSign, invCount, normalWord,
        Gen.isCre, Gen.isAnn, contraction]
    | cre j =>
      have hcar := FermionCAR.ann_cre (ι := ι) (A := A) i j
      simp [wordOp, genOp, normalOrderedProduct, normalSign, invCount, normalWord,
        Gen.isCre, Gen.isAnn, contraction]
      rw [← hcar]
      abel
  | cre i =>
    cases h with
    | ann j =>
      simp [wordOp, genOp, normalOrderedProduct, normalSign, invCount, normalWord,
        Gen.isCre, Gen.isAnn, contraction]
    | cre j =>
      simp [wordOp, genOp, normalOrderedProduct, normalSign, invCount, normalWord,
        Gen.isCre, Gen.isAnn, contraction]


end WICK
