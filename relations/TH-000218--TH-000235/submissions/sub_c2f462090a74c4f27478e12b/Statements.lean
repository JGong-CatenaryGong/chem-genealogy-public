import Definitions

/-!
# ChemRelation — statements

The relation is a `conditionalComposition`: the left endpoint supplies
continuity of the exact fractional-charge KS energy curve under admissibility
of all adjacent integer intervals; the right endpoint supplies the compact
domain seam-accessibility dichotomy for any continuous two-level coefficient
functions. Specializing to `a = S.energy`, `b = d = 0` turns the CISEAM gap
into `|S.energy|` and the seam into the zero set of `S.energy`.
-/

noncomputable section

namespace ChemRelation

open ChemLean.KSIPT
open ChemLean.KSIPT.ExactKSModel
open CISEAM

/-- The diagonal-specialized CISEAM gap is the absolute value of the KS
fractional-charge energy. -/
def ksGapAbsStatement : Prop :=
  ∀ (S : ExactKSModel) (x : ℝ), ksGap S x = |S.energy x|

/-- The diagonal-specialized CISEAM seam is the zero set of the KS energy. -/
def ksSeamZeroSetStatement : Prop :=
  ∀ S : ExactKSModel, ksSeam S = {x : ℝ | S.energy x = 0}

/-- Under admissibility of every integer interval (so the left endpoint gives
global continuity), every compact subset of `Q = ℝ` has either a uniform
positive diagonal gap or an accessible zero-gap point. -/
def ksCompactDichotomyStatement : Prop :=
  ∀ (S : ExactKSModel), (∀ M : ℤ, IntervalAdmissible S M) →
    ∀ D : Set ℝ, IsCompact D →
      (∃ ε > 0, ∀ x ∈ D, ε ≤ ksGap S x) ∨
        (∃ x ∈ D, ksGap S x = 0)

/-- If a compact-domain seam is excluded, no confined continuous path reaches
the diagonal seam. -/
def ksPathExclusionStatement : Prop :=
  ∀ (S : ExactKSModel) {D : Set ℝ}, D ∩ ksSeam S = ∅ →
    ∀ γ : CISEAM.ConfinedPath D,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ ksSeam S

/-- If the diagonal seam meets the confined domain, a zero-gap point is
accessible. -/
def ksZeroAccessibleStatement : Prop :=
  ∀ (S : ExactKSModel) {D : Set ℝ}, (D ∩ ksSeam S).Nonempty →
    ∃ x ∈ D, ksGap S x = 0

/-- Composite relation result. -/
def ResultStatement : Prop :=
  ksGapAbsStatement ∧ ksSeamZeroSetStatement ∧ ksCompactDichotomyStatement ∧
    ksPathExclusionStatement ∧ ksZeroAccessibleStatement

/-- Concrete witness using the left `linearModel` energy `E(x) = -x`: the
diagonal gap at `0` is `0`, at `1` is `1`, on `[1,2]` it is at least `1`, and
`[1,2]` contains no seam point. -/
def witnessStatement : Prop :=
  ksGap ChemLean.KSIPT.ExactKSModel.linearModel 0 = 0 ∧
  ksGap ChemLean.KSIPT.ExactKSModel.linearModel 1 = 1 ∧
  (∀ x ∈ Set.Icc (1 : ℝ) 2,
    1 ≤ ksGap ChemLean.KSIPT.ExactKSModel.linearModel x) ∧
  (∀ x ∈ Set.Icc (1 : ℝ) 2,
    x ∉ ksSeam ChemLean.KSIPT.ExactKSModel.linearModel)

end ChemRelation
