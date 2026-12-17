/-
  Analytic and algebraic lemmas for TH-000255 (AIEHET):
  finite heterogeneous local-decay model.

  Contents:
  * `emission_zero`: `I(0) = 1`;
  * `hasDerivAt_emission_zero` / `initialSlope_eq`: `I'(0) = -λ̄`;
  * `hasDerivAt_deriv_emission_zero` / `initialCurvature_eq`: `I''(0) = ∑ w_i λ_i²`;
  * `weightedVariance_eq`: `Var_w(λ) = ∑ w_i λ_i² - λ̄²`;
  * `curvatureInvariant_eq_weightedVariance`: `I''(0)I(0) - (I'(0))² = Var_w(λ)`;
  * `curvatureInvariant_nonneg`, `weightedVariance_eq_zero_iff_all_equal`,
    `curvatureInvariant_pos_iff_distinct_rates`: nonnegativity and the strict
    variance criterion.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

open Classical
open scoped BigOperators

namespace AIEHET

/-- At `t = 0` every exponential factor equals `1`, so the normalized emission
    trace satisfies `I(0) = ∑ i, w i = 1`. -/
lemma emission_zero {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    emission M 0 = 1 := by
  unfold emission
  simp [M.w_sum]

/-- Derivative of one exponential decay term
    `fun s => a * exp(-(b * s))` at `t`: it is
    `-(a * b) * exp(-(b * t))`. -/
lemma hasDerivAt_expTerm (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a * Real.exp (-(b * s)))
      (-(a * b) * Real.exp (-(b * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(b * s)) (-b) t := by
    have h1 : HasDerivAt (fun s : ℝ => b * s) b t := hasDerivAt_const_mul b
    exact h1.neg
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(b * s)))
      (Real.exp (-(b * t)) * (-b)) t := hlin.exp
  have h3 : HasDerivAt (fun s : ℝ => a * Real.exp (-(b * s)))
      (a * (Real.exp (-(b * t)) * (-b))) t := h2.const_mul a
  convert h3 using 1
  ring

/-- Derivative of the normalized emission trace:
    `I'(t) = ∑ i, -(w_i λ_i) * exp(-(λ_i t))`. -/
lemma hasDerivAt_emission {ι : Type*} [Fintype ι] (M : DecayModel ι) (t : ℝ) :
    HasDerivAt (emission M)
      (∑ i : ι, -(M.w i * M.rate i) * Real.exp (-(M.rate i * t))) t := by
  unfold emission
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_expTerm (M.w i) (M.rate i) t

/-- Initial derivative identity: `I'(0) = -∑ i, w_i λ_i = -λ̄`. -/
lemma hasDerivAt_emission_zero {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    HasDerivAt (emission M) (-(meanRate M)) 0 := by
  have h := hasDerivAt_emission M 0
  convert h using 1
  unfold meanRate
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- `initialSlope M = -meanRate M`, i.e. `I'(0) = -λ̄`. -/
lemma initialSlope_eq {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    initialSlope M = -meanRate M :=
  (hasDerivAt_emission_zero M).deriv

/-- The initial logarithmic slope satisfies `-I'(0)/I(0) = λ̄`; since
    `I(0) = 1`, this is `-initialSlope M = meanRate M`. -/
lemma neg_initialSlope_eq_meanRate {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    -initialSlope M = meanRate M := by
  rw [initialSlope_eq]
  ring

/-- The derivative function `deriv (emission M)` has the explicit sum form
    `fun t => ∑ i, -(w_i λ_i) * exp(-(λ_i t))`. -/
lemma deriv_emission_eq {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    deriv (emission M) =
      fun t : ℝ => ∑ i : ι, -(M.w i * M.rate i) * Real.exp (-(M.rate i * t)) := by
  funext t
  exact (hasDerivAt_emission M t).deriv

/-- Derivative of `deriv (emission M)`:
    `I''(t) = ∑ i, (w_i λ_i²) * exp(-(λ_i t))`. -/
lemma hasDerivAt_deriv_emission {ι : Type*} [Fintype ι] (M : DecayModel ι) (t : ℝ) :
    HasDerivAt (deriv (emission M))
      (∑ i : ι, -(M.w i * M.rate i) * (-(M.rate i)) *
        Real.exp (-(M.rate i * t))) t := by
  rw [deriv_emission_eq]
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s : ℝ => -(M.w i * M.rate i) * Real.exp (-(M.rate i * s)))
        (-(-(M.w i * M.rate i) * M.rate i) * Real.exp (-(M.rate i * t))) t := by
    intro i _
    exact hasDerivAt_expTerm (-(M.w i * M.rate i)) (M.rate i) t
  have hsum := HasDerivAt.fun_sum h
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Initial second derivative identity: `I''(0) = ∑ i, w_i λ_i²`. -/
lemma hasDerivAt_deriv_emission_zero {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    HasDerivAt (deriv (emission M)) (secondMoment M) 0 := by
  have h := hasDerivAt_deriv_emission M 0
  convert h using 1
  unfold secondMoment
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

/-- `initialCurvature M = secondMoment M`, i.e. `I''(0) = ∑ i, w_i λ_i²`. -/
lemma initialCurvature_eq {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    initialCurvature M = secondMoment M :=
  (hasDerivAt_deriv_emission_zero M).deriv

/-- Algebraic variance identity:
    `Var_w(λ) = ∑ i, w_i λ_i² - λ̄²`. -/
lemma weightedVariance_eq {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    weightedVariance M = secondMoment M - (meanRate M) ^ 2 := by
  unfold weightedVariance secondMoment meanRate
  let μ : ℝ := ∑ i : ι, M.w i * M.rate i
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      M.w i * (M.rate i - μ) ^ 2 =
        M.w i * (M.rate i) ^ 2 - (2 * μ) * (M.w i * M.rate i) + μ ^ 2 * M.w i := by
    intro i _
    ring
  calc
    ∑ i : ι, M.w i * (M.rate i - μ) ^ 2
        = ∑ i : ι, (M.w i * (M.rate i) ^ 2 - (2 * μ) * (M.w i * M.rate i) +
            μ ^ 2 * M.w i) := Finset.sum_congr rfl hterm
    _ = (∑ i : ι, M.w i * (M.rate i) ^ 2) -
          (∑ i : ι, (2 * μ) * (M.w i * M.rate i)) +
          (∑ i : ι, μ ^ 2 * M.w i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ i : ι, M.w i * (M.rate i) ^ 2) - (2 * μ) * μ + μ ^ 2 * 1 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, M.w_sum]
    _ = (∑ i : ι, M.w i * (M.rate i) ^ 2) - μ ^ 2 := by
      ring

/-- Curvature identity of the card:
    `I''(0) * I(0) - (I'(0))^2 = ∑ i, w_i (λ_i - λ̄)^2 = Var_w(λ)`. -/
lemma curvatureInvariant_eq_weightedVariance {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    curvatureInvariant M = weightedVariance M := by
  unfold curvatureInvariant
  rw [initialCurvature_eq, initialSlope_eq, emission_zero, weightedVariance_eq]
  ring

/-- Nonnegativity of the rate variance:
    `Var_w(λ) = ∑ i, w_i (λ_i - λ̄)^2 ≥ 0`, because every weight is positive
    and every square is nonnegative. -/
lemma weightedVariance_nonneg {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    0 ≤ weightedVariance M := by
  unfold weightedVariance
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (le_of_lt (M.w_pos i)) (sq_nonneg _)

/-- Nonnegativity of the curvature invariant
    `I''(0)I(0) - (I'(0))^2 ≥ 0`. -/
lemma curvatureInvariant_nonneg {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    0 ≤ curvatureInvariant M := by
  rw [curvatureInvariant_eq_weightedVariance]
  exact weightedVariance_nonneg M

/-- Vanishing criterion: the weighted variance is zero iff all environment
    decay rates coincide. -/
lemma weightedVariance_eq_zero_iff_all_equal {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    weightedVariance M = 0 ↔ ∀ i j : ι, M.rate i = M.rate j := by
  constructor
  · intro hzero i j
    have hnonneg : ∀ k ∈ (Finset.univ : Finset ι),
        0 ≤ M.w k * (M.rate k - meanRate M) ^ 2 := by
      intro k _
      exact mul_nonneg (le_of_lt (M.w_pos k)) (sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    have hi := hterm i (Finset.mem_univ i)
    have hj := hterm j (Finset.mem_univ j)
    have hsq_i : (M.rate i - meanRate M) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hi with hw | hs
      · exact absurd hw (ne_of_gt (M.w_pos i))
      · exact hs
    have hsq_j : (M.rate j - meanRate M) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hj with hw | hs
      · exact absurd hw (ne_of_gt (M.w_pos j))
      · exact hs
    have hrate_i : M.rate i = meanRate M := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_i)
    have hrate_j : M.rate j = meanRate M := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_j)
    rw [hrate_i, hrate_j]
  · intro hall
    unfold weightedVariance
    apply Finset.sum_eq_zero
    intro i _
    have hmean_i : meanRate M = M.rate i := by
      unfold meanRate
      calc
        ∑ j : ι, M.w j * M.rate j = ∑ j : ι, M.w j * M.rate i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hall j i]
        _ = (∑ j : ι, M.w j) * M.rate i := by rw [Finset.sum_mul]
        _ = M.rate i := by rw [M.w_sum, one_mul]
    rw [← hmean_i, sub_self]
    simp

/-- Strict variance criterion: the weighted variance is strictly positive iff
    there exist two environments with distinct decay rates. -/
lemma weightedVariance_pos_iff_distinct_rates {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    0 < weightedVariance M ↔ ∃ i j : ι, M.rate i ≠ M.rate j := by
  constructor
  · intro hpos
    by_contra h
    have hall : ∀ i j : ι, M.rate i = M.rate j := by
      intro i j
      by_contra hij
      exact h ⟨i, j, hij⟩
    have hzero := (weightedVariance_eq_zero_iff_all_equal M).mpr hall
    linarith
  · rintro ⟨i, j, hij⟩
    have hzero : weightedVariance M ≠ 0 := by
      intro h0
      have hall := (weightedVariance_eq_zero_iff_all_equal M).mp h0
      exact hij (hall i j)
    have hnonneg := weightedVariance_nonneg M
    exact lt_of_le_of_ne hnonneg (Ne.symm hzero)

/-- Strict curvature criterion of the card:
    `0 < I''(0)I(0) - (I'(0))^2` iff there exist two environments with distinct
    decay rates. -/
lemma curvatureInvariant_pos_iff_distinct_rates {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    0 < curvatureInvariant M ↔ ∃ i j : ι, M.rate i ≠ M.rate j := by
  rw [curvatureInvariant_eq_weightedVariance]
  exact weightedVariance_pos_iff_distinct_rates M

/-- Curvature invariant vanishes iff all environment decay rates coincide. -/
lemma curvatureInvariant_eq_zero_iff_all_equal {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    curvatureInvariant M = 0 ↔ ∀ i j : ι, M.rate i = M.rate j := by
  rw [curvatureInvariant_eq_weightedVariance]
  exact weightedVariance_eq_zero_iff_all_equal M

end AIEHET
