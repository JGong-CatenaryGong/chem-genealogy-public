import Proofs.Dispersion
import Mathlib.Tactic.NormNum

/-!
# Concrete non-vacuity witness

A unit-mobility, unit-gradient-coefficient example with curvature $-1$
separates the fastest mode from the zero-growth cutoff and exhibits one growing
and one decaying mode.

迁移率与梯度系数均取 1、曲率取 $-1$ 的实例把最快模式与零增长截止模式区分开，
并同时给出一个增长模和一个衰减模。
-/

noncomputable section

namespace CHSPIN

/-- A concrete non-vacuity check: the cutoff has zero growth, the selected mode
has strictly greater growth, and the band contains both growing and decaying
sides.  The first conjunct uses the global-peak theorem, not just unfolding. -/
theorem witness_fastest_growth_separation :
    growthRate 1 1 (-1) 1 < growthRate 1 1 (-1) (fastestWavenumber 1 (-1)) ∧
      0 < growthRate 1 1 (-1) (1 / 2) ∧
      growthRate 1 1 (-1) 2 < 0 := by
  constructor
  · rw [growthRate_at_fastest 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [growthRate, peakGrowth]
  constructor
  · norm_num [growthRate]
  · norm_num [growthRate]

end CHSPIN
