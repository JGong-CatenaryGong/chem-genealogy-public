import Statements

/-!
# Deficiency-zero theorem: entry point

Thin entry module exporting the main statement bundle: deficiency arithmetic
plus the complex-balance divergence identity.
-/

namespace D0T

/-- Entry-point form of the main result: deficiency arithmetic and
complex-balance stationarity. -/
theorem Theory_result :
    (∀ N : NetworkData, deficiency N = 0 ↔ N.m ≤ N.ell + N.s) ∧
    (∀ N : NetworkData, 0 < deficiency N ↔ N.ell + N.s < N.m) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (N : ComplexNetwork ι) (w : ι → ℝ)
        (x : ι → ℝ), ComplexBalanced N x → weightedFlux N w x = 0) :=
  ⟨deficiency_eq_zero_iff, deficiency_pos_iff,
    fun N w x h => complex_balanced_stationary N w x h⟩

end D0T
