import Proofs.Limits

/-!
# Assembled results and non-vacuity witness

`equilibrium_main` collects the three transient-regime statements of the card into a single
theorem; `nontriviality` exhibits a concrete admissible parameter set, so none of the
hypotheses is contradictory and the limit is not attained at `t = 0`.
-/

namespace EQChain

open Filter Topology

/-- Main theorem of the theory card: the long-time nucleus-number ratio and the long-time
activity ratio take the transient values `λ₁/(λ₂-λ₁)` and `λ₂/(λ₂-λ₁)`, while the ratio is
strictly below its limit at every finite positive time and vanishes at `t = 0`. -/
theorem equilibrium_main {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁) (h21 : lam₁ < lam₂) :
    MainStatement N₁₀ lam₁ lam₂ :=
  ⟨numberRatio_tendsto_limit hN h1 h21, activityRatio_tendsto_limit hN h1 h21,
    finite_time_below_limit hN h1 h21⟩

/-- Non-vacuity witness: with `N₁(0) = 1`, `λ₁ = 1`, `λ₂ = 3` the ratio starts at `0`, has
strictly positive limit `1/2`, and is already strictly positive at `t = 1`. -/
theorem nontriviality : NontrivialityStatement := by
  refine ⟨(1 : ℝ), (1 : ℝ), (3 : ℝ), by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact numberRatio_zero (1 : ℝ) (1 : ℝ) (3 : ℝ)
  · norm_num [transientNumberRatioLimit]
  · have hexp_lt : Real.exp (-(((3 : ℝ) - 1) * 1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hpos : 0 < 1 - Real.exp (-(((3 : ℝ) - 1) * 1)) := by
      linarith [Real.exp_pos (-((3 : ℝ) - 1) * 1)]
    have hc : 0 < (1 : ℝ) / ((3 : ℝ) - 1) := by norm_num
    rw [numberRatio_eq (by norm_num) (by norm_num) 1]
    exact mul_pos hc hpos

end EQChain
