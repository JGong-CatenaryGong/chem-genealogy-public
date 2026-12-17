import Statements

noncomputable section

open Filter Asymptotics
open scoped BigOperators Topology

namespace R12F12

/-- Explicit tail bound for any partial-wave model with channel decay exponent
`p ≥ 2`: for every `L ≥ 1`, `|E_∞ - E_L| ≤ C/(p - 1) · L^{-(p - 1)}`. -/
theorem partialWaveModel_tail_bound (M : PartialWaveModel) (hp : 2 ≤ M.exponent) :
    ∀ L : ℕ, 1 ≤ L →
      |M.completeEnergy - M.truncatedEnergy L| ≤
        (M.boundConstant / ((M.exponent : ℝ) - 1)) * decay (M.exponent - 1) L := by
  obtain ⟨_, hbound⟩ :=
    tail_error_bound_of_channel_decay hp M.boundConstant_pos M.increment_bound
  intro L hL
  simpa [PartialWaveModel.completeEnergy, PartialWaveModel.truncatedEnergy] using hbound L hL

/-- General Big-O theorem: per-channel decay `ΔE_ℓ = O(ℓ^{-p})` for `p ≥ 2`
implies accumulated truncation error `E_∞ - E_L = O(L^{-(p - 1)})`. -/
theorem partialWaveModel_tail_isBigO (M : PartialWaveModel) (hp : 2 ≤ M.exponent) :
    (fun L : ℕ => M.completeEnergy - M.truncatedEnergy L) =O[Filter.atTop]
      (fun L : ℕ => decay (M.exponent - 1) L) := by
  refine Asymptotics.IsBigO.of_bound (M.boundConstant / ((M.exponent : ℝ) - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with L hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h := partialWaveModel_tail_bound M hp L hL
  have hdec_nonneg : 0 ≤ decay (M.exponent - 1) L := decay_nonneg _ _
  rw [abs_of_nonneg hdec_nonneg]
  exact h

/-- Conventional orbital-only second-order pair model: explicit tail bound with
the cubic error profile `L^{-3}`. -/
theorem conventional_pair_tail_bound (M : ConventionalPairModel) :
    ∀ L : ℕ, 1 ≤ L →
      |M.model.completeEnergy - M.model.truncatedEnergy L| ≤
        (M.model.boundConstant / 3) * decay 3 L := by
  have hp : 2 ≤ M.model.exponent := by
    rw [M.exponent_eq_four]
    norm_num
  have h := partialWaveModel_tail_bound M.model hp
  intro L hL
  have hL' := h L hL
  rw [M.exponent_eq_four] at hL'
  norm_num at hL'
  exact hL'

/-- Conventional orbital-only partial-wave truncation accumulates cubic basis
error `E_∞ - E_L = O(L^{-3})`. -/
theorem conventional_pair_tail_isBigO (M : ConventionalPairModel) :
    (fun L : ℕ => M.model.completeEnergy - M.model.truncatedEnergy L) =O[Filter.atTop]
      (fun L : ℕ => decay 3 L) := by
  have hp : 2 ≤ M.model.exponent := by
    rw [M.exponent_eq_four]
    norm_num
  have h := partialWaveModel_tail_isBigO M.model hp
  rw [M.exponent_eq_four] at h
  norm_num at h
  exact h

/-- R12–F12 explicitly correlated second-order pair model: explicit tail bound
with the seventh-order error profile `L^{-7}`. -/
theorem f12_pair_tail_bound (M : F12PairModel) :
    ∀ L : ℕ, 1 ≤ L →
      |M.model.completeEnergy - M.model.truncatedEnergy L| ≤
        (M.model.boundConstant / 7) * decay 7 L := by
  have hp : 2 ≤ M.model.exponent := by
    rw [M.exponent_eq_eight]
    norm_num
  have h := partialWaveModel_tail_bound M.model hp
  intro L hL
  have hL' := h L hL
  rw [M.exponent_eq_eight] at hL'
  norm_num at hL'
  exact hL'

/-- The defining R12–F12 partial-wave convergence statement: with explicitly
correlated increments `ΔE_ℓ^{F12} = O(ℓ^{-8})`, the accumulated basis error is
`E_∞^{F12} - E_L^{F12} = O(L^{-7})`. -/
theorem f12_pair_tail_isBigO (M : F12PairModel) :
    (fun L : ℕ => M.model.completeEnergy - M.model.truncatedEnergy L) =O[Filter.atTop]
      (fun L : ℕ => decay 7 L) := by
  have hp : 2 ≤ M.model.exponent := by
    rw [M.exponent_eq_eight]
    norm_num
  have h := partialWaveModel_tail_isBigO M.model hp
  rw [M.exponent_eq_eight] at h
  norm_num at h
  exact h

/-- The first-order wavefunction carried by an R12–F12 pair model has a geminal
factor whose short-distance expansion contains a nonzero `r₁₂` term. -/
theorem f12_pair_wavefunction_has_r12 (M : F12PairModel) :
    ∃ c : ℝ, c ≠ 0 ∧
      (fun r : ℝ => M.wavefunction.geminalFactor r - c * r) =o[𝓝[>] (0 : ℝ)]
        (fun r : ℝ => r) :=
  M.wavefunction.has_r12_expansion

/-- For any conventional and any R12–F12 model, the two accumulated errors obey
the respective cubic and seventh-order Big-O profiles. -/
theorem conventional_and_f12_error_orders (C : ConventionalPairModel) (F : F12PairModel) :
    ((fun L : ℕ => C.model.completeEnergy - C.model.truncatedEnergy L) =O[Filter.atTop]
        (fun L : ℕ => decay 3 L)) ∧
      ((fun L : ℕ => F.model.completeEnergy - F.model.truncatedEnergy L) =O[Filter.atTop]
        (fun L : ℕ => decay 7 L)) :=
  ⟨conventional_pair_tail_isBigO C, f12_pair_tail_isBigO F⟩

end R12F12
