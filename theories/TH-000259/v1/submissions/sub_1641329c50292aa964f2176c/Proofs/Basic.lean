import Definitions

/-!
# Basic electron-pair counts (TH-000259)

For `N` electrons there are `N(N-1)` ordered pairs and `N(N-1)/2` unique unordered pairs.
The theorem `uniquePairCount_two_mul` proves that twice the unique-pair count is exactly the
ordered-pair count.
-/

noncomputable section

namespace PDEN2

/-- For `N = n + 2`, the ordered pair count is `(n + 2)(n + 1)`. -/
theorem orderedPairCount_succ_succ (n : ℕ) :
    orderedPairCount (n + 2) = (n + 2) * (n + 1) := by
  simp [orderedPairCount]

/-- The ordered pair count is positive for every `N = n + 2 ≥ 2`. -/
theorem orderedPairCount_pos (n : ℕ) :
    0 < orderedPairCount (n + 2) := by
  rw [orderedPairCount_succ_succ]
  positivity

/-- Twice the number of unique electron pairs equals the number of ordered electron pairs. -/
theorem uniquePairCount_two_mul (N : ℕ) :
    2 * uniquePairCount N = orderedPairCount N := by
  unfold uniquePairCount orderedPairCount
  have hdiv : 2 ∣ N * (N - 1) := Nat.two_dvd_mul_sub_one N
  rw [Nat.mul_div_cancel' hdiv]

/-- The spin-suppressed three-dimensional pair density has dimension `L⁻⁶`. -/
theorem pairDensityDim_eq : pairDensityDim = { L := -6 } := by
  ext <;> simp [pairDensityDim, ChemLean.Kernel.Dimension.pow, ChemLean.Kernel.Dimension.volume]

end PDEN2
