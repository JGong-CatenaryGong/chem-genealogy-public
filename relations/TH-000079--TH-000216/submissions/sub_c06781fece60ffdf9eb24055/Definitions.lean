import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Hückel chain spectra (TH-000079) vs selected CI (TH-000216)

The left endpoint supplies explicit eigenpairs of the open-chain Hückel
Hamiltonian on `Fin N → ℝ`. The right endpoint proves the abstract
Rayleigh–Ritz inequality on any real inner product space. This bridge
transports the Hückel chain operator to `EuclideanSpace ℝ (Fin N)` and views
each normalized chain eigenmode as a one-dimensional trial subspace for the
selected-CI variational principle.
-/

noncomputable section

namespace ChemRelation

open HMOSPEC SCI
open scoped BigOperators

/-- The Hückel chain operator `chainOperator α β N`, transported along the
canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin N)` and
`Fin N → ℝ`. -/
noncomputable def chainEuclidOp (α β : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ
  LinearMap.toContinuousLinearMap
    (e.symm.toLinearMap.comp ((chainOperator α β N).comp e.toLinearMap))

/-- Pointwise agreement of the transported chain operator with the original
Hückel operator on coordinate vectors. -/
lemma chainEuclidOp_toLp (α β : ℝ) (N : ℕ) (v : Fin N → ℝ) :
    chainEuclidOp α β N (WithLp.toLp 2 v) = WithLp.toLp 2 (chainOperator α β N v) := by
  unfold chainEuclidOp
  change WithLp.toLp 2 (chainOperator α β N (WithLp.ofLp (WithLp.toLp 2 v))) =
    WithLp.toLp 2 (chainOperator α β N v)
  rw [WithLp.ofLp_toLp]

/-- The normalized `j`-th open-chain Hückel eigenvector, regarded as a vector
of the Euclidean space used by the selected-CI variational theorem. -/
def chainMode {N : ℕ} (j : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (chainCoeff (N := N) j)

/-- The one-dimensional trial subspace spanned by the `j`-th Hückel eigenmode. -/
noncomputable def chainModeSubspace {N : ℕ} (j : Fin N) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ {chainMode (N := N) j}

end ChemRelation
