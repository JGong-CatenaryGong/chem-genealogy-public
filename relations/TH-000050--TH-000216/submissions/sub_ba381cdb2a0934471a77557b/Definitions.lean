import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Data.Matrix.Basic

/-!
# ChemRelation — Linear Variation (TH-000050) vs Selected-CI (TH-000216)

The selected-CI model of the right endpoint works in the finite determinant
basis `Ref ⊕ Ext`; the left endpoint's Rayleigh–Ritz setup is expressed for
`Fin M`-indexed vectors with a basis matrix `F`, Hamiltonian `A` and overlap
`S = Fᵀ F`.

This file builds the bridge objects:

* `detEquiv` enumerates the determinant basis `Ref ⊕ Ext` by `Fin K`,
  `K = |Ref| + |Ext|`;
* `entry` is the full-CI Hamiltonian matrix element in that basis
  (`refEnergy` on the reference block, `diag + externalCoupling I I` on the
  external diagonal, `coupling` on the reference–external block,
  `externalCoupling` off the external diagonal);
* `fullCIMatrix` is the resulting `K × K` matrix;
* `toState` reindexes a coefficient vector into a state on `Ref ⊕ Ext`.

The left basis matrix is the identity (`F = 1`): trial functions are the
determinant basis vectors themselves, so the overlap matrix is the identity
and the coefficient vector is the state vector.
-/

namespace ChemRelation

open scoped BigOperators Matrix
open Classical

/-- Index type of the determinant basis, `K = |Ref| + |Ext|`. -/
abbrev detIndex (Ref Ext : Type*) [Fintype Ref] [Fintype Ext] :=
  Fin (Fintype.card (Ref ⊕ Ext))

/-- Enumeration of the determinant basis. -/
noncomputable def detEquiv (Ref Ext : Type*) [Fintype Ref] [Fintype Ext] :
    Ref ⊕ Ext ≃ detIndex Ref Ext :=
  Fintype.equivFin (Ref ⊕ Ext)

/-- Full-CI Hamiltonian matrix element between two determinants. -/
noncomputable def entry {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) : Ref ⊕ Ext → Ref ⊕ Ext → ℝ
  | Sum.inl P, Sum.inl Q => if P = Q then M.refEnergy P else 0
  | Sum.inl P, Sum.inr I => M.coupling I P
  | Sum.inr I, Sum.inl P => M.coupling I P
  | Sum.inr I, Sum.inr J =>
      if I = J then M.diag I + M.externalCoupling I I else M.externalCoupling I J

/-- The full-CI Hamiltonian as a `K × K` real matrix. -/
noncomputable def fullCIMatrix {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) :
    LinearVariation.ExactHamiltonian (Fintype.card (Ref ⊕ Ext)) :=
  Matrix.of (fun i j => entry M ((detEquiv Ref Ext).symm i) ((detEquiv Ref Ext).symm j))

/-- Reindex a coefficient vector on `Fin K` into a state on `Ref ⊕ Ext`. -/
noncomputable def toState {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (c : detIndex Ref Ext → ℝ) : Ref ⊕ Ext → ℝ :=
  fun z => c (detEquiv Ref Ext z)

/-- Reindex a state on `Ref ⊕ Ext` into a coefficient vector on `Fin K`. -/
noncomputable def toCoeff {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (x : Ref ⊕ Ext → ℝ) : detIndex Ref Ext → ℝ :=
  fun i => x ((detEquiv Ref Ext).symm i)

end ChemRelation
