import Definitions

/-!
# ChemRelation — statements

The relation composes TH-000050 (Linear Variation / Rayleigh–Ritz) with
TH-000216 (Selected-CI).  The bridge statements identify the full-CI
determinant basis with the left endpoint's trial basis `F = 1`:

* `symmetryStatement` — the full-CI matrix built from `SCI.FullCIModel` is
  symmetric (left endpoint's `A.IsSymm` hypothesis);
* `quadFormStatement` — the right endpoint's quadratic form `quadForm` equals
  the left endpoint's coefficient-space form `c ⬝ᵥ (A *ᵥ c)`;
* `dotStatement` — the right endpoint's squared norm `dot` equals `c ⬝ᵥ c`;
* `compositionStatement` — given a left-endpoint `SpectralResolution` of the
  full-CI matrix, the right endpoint's `SCI.IsGroundEnergy` holds for the
  full-CI quadratic form with the lowest eigenvalue.
-/

namespace ChemRelation

open scoped BigOperators Matrix
open Classical

/-- The full-CI matrix is symmetric. -/
def symmetryStatement : Prop :=
  ∀ (Ref Ext : Type) [Fintype Ref] [Fintype Ext] (M : SCI.FullCIModel Ref Ext),
    (fullCIMatrix M).IsSymm

/-- The full-CI quadratic form is the left endpoint's matrix quadratic form. -/
def quadFormStatement : Prop :=
  ∀ (Ref Ext : Type) [Fintype Ref] [Fintype Ext] (M : SCI.FullCIModel Ref Ext)
    (c : detIndex Ref Ext → ℝ),
    SCI.FullCIModel.quadForm M (toState c) = c ⬝ᵥ (fullCIMatrix M *ᵥ c)

/-- The squared norm of the full-CI space is the coefficient-space dot product. -/
def dotStatement : Prop :=
  ∀ (Ref Ext : Type) [Fintype Ref] [Fintype Ext] (_M : SCI.FullCIModel Ref Ext)
    (c : detIndex Ref Ext → ℝ),
    SCI.FullCIModel.dot (toState c) = c ⬝ᵥ c

/-- Composition result: the left endpoint's variational ground bound, applied
to the right endpoint's full-CI quadratic form, yields the right endpoint's
`IsGroundEnergy` characterization. -/
def compositionStatement : Prop :=
  ∀ (Ref Ext : Type) [Fintype Ref] [Fintype Ext] (M : SCI.FullCIModel Ref Ext)
    (R : LinearVariation.SpectralResolution (fullCIMatrix M)),
    SCI.IsGroundEnergy (SCI.FullCIModel.quadForm M) (SCI.FullCIModel.dot) (R.energy R.lowest)

/-- Composite relation result. -/
def ResultStatement : Prop :=
  symmetryStatement ∧ quadFormStatement ∧ dotStatement ∧ compositionStatement

end ChemRelation
