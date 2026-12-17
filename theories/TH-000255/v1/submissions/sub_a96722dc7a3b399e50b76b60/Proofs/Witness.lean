/-
  Concrete non-vacuity and nontriviality witnesses for TH-000255 (AIEHET).

  * `witnessHomogeneous`: a one-environment model with a single rate `3`;
    its curvature invariant is `0` (homogeneous exponential decay, strict
    inequality fails).
  * `witnessHeterogeneous`: a two-environment model on `Fin 2` with weights
    `1/2, 1/2` and rates `0, 2`; its mean rate is `1`, second moment `2`,
    curvature invariant `1 > 0`, and the two rates are distinct (strict
    inequality holds).
-/
import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section

open Classical
open scoped BigOperators

namespace AIEHET

/-- Homogeneous witness: one local environment with weight `1` and rate `3`. -/
noncomputable def witnessHomogeneous : DecayModel Unit where
  w := fun _ => 1
  w_pos := by intro i; norm_num
  w_sum := by simp
  rate := fun _ => 3
  rate_nonneg := by intro i; norm_num

/-- Heterogeneous witness: two local environments with weights `1/2, 1/2`
    and distinct rates `0` and `2`. -/
noncomputable def witnessHeterogeneous : DecayModel (Fin 2) where
  w := fun i => if i = 0 then (1 / 2 : ℝ) else 1 / 2
  w_pos := by
    intro i
    by_cases h : i = 0 <;> simp [h]
  w_sum := by
    rw [Fin.sum_univ_two]
    simp
    norm_num
  rate := fun i => if i = 0 then 0 else 2
  rate_nonneg := by
    intro i
    by_cases h : i = 0 <;> simp [h]

lemma witness_homogeneous_mean : meanRate witnessHomogeneous = 3 := by
  unfold meanRate
  simp [witnessHomogeneous]

lemma witness_homogeneous_second : secondMoment witnessHomogeneous = 9 := by
  unfold secondMoment
  simp [witnessHomogeneous]
  norm_num

lemma witness_homogeneous_emission_formula (t : ℝ) :
    emission witnessHomogeneous t = Real.exp (-(3 * t)) := by
  unfold emission
  simp [witnessHomogeneous]

lemma witness_homogeneous_slope : initialSlope witnessHomogeneous = -3 := by
  rw [initialSlope_eq, witness_homogeneous_mean]

lemma witness_homogeneous_curvature_value : initialCurvature witnessHomogeneous = 9 := by
  rw [initialCurvature_eq, witness_homogeneous_second]

lemma witness_homogeneous_variance : weightedVariance witnessHomogeneous = 0 := by
  rw [weightedVariance_eq, witness_homogeneous_second, witness_homogeneous_mean]
  norm_num

lemma witness_homogeneous_curvature : curvatureInvariant witnessHomogeneous = 0 := by
  rw [curvatureInvariant_eq_weightedVariance, witness_homogeneous_variance]

lemma witness_homogeneous_not_strict : ¬ (0 < curvatureInvariant witnessHomogeneous) := by
  rw [witness_homogeneous_curvature]
  norm_num

lemma witness_homogeneous_not_distinct :
    ¬ ∃ i j : Unit, witnessHomogeneous.rate i ≠ witnessHomogeneous.rate j := by
  rintro ⟨i, j, hij⟩
  exact hij rfl

lemma witness_hetero_mean : meanRate witnessHeterogeneous = 1 := by
  unfold meanRate
  rw [Fin.sum_univ_two]
  simp [witnessHeterogeneous]

lemma witness_hetero_second : secondMoment witnessHeterogeneous = 2 := by
  unfold secondMoment
  rw [Fin.sum_univ_two]
  simp [witnessHeterogeneous]
  norm_num

lemma witness_hetero_emission_formula (t : ℝ) :
    emission witnessHeterogeneous t =
      (1 / 2) + (1 / 2) * Real.exp (-(2 * t)) := by
  unfold emission
  rw [Fin.sum_univ_two]
  simp [witnessHeterogeneous]

lemma witness_hetero_slope : initialSlope witnessHeterogeneous = -1 := by
  rw [initialSlope_eq, witness_hetero_mean]

lemma witness_hetero_curvature_value : initialCurvature witnessHeterogeneous = 2 := by
  rw [initialCurvature_eq, witness_hetero_second]

lemma witness_hetero_variance : weightedVariance witnessHeterogeneous = 1 := by
  rw [weightedVariance_eq, witness_hetero_second, witness_hetero_mean]
  norm_num

lemma witness_hetero_curvature : curvatureInvariant witnessHeterogeneous = 1 := by
  rw [curvatureInvariant_eq_weightedVariance, witness_hetero_variance]

lemma witness_hetero_strict : 0 < curvatureInvariant witnessHeterogeneous := by
  rw [witness_hetero_curvature]
  norm_num

lemma witness_hetero_distinct_rates :
    ∃ i j : Fin 2, witnessHeterogeneous.rate i ≠ witnessHeterogeneous.rate j := by
  refine ⟨0, 1, ?_⟩
  simp [witnessHeterogeneous]

lemma witness_hetero_strict_iff_holds :
    0 < curvatureInvariant witnessHeterogeneous ↔
      ∃ i j : Fin 2, witnessHeterogeneous.rate i ≠ witnessHeterogeneous.rate j := by
  rw [witness_hetero_curvature]
  constructor
  · intro _
    exact witness_hetero_distinct_rates
  · intro _
    norm_num

end AIEHET
