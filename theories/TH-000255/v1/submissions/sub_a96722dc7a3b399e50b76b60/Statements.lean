/-
  Main statements for TH-000255 (AIEHET): Amorphous and Disordered Aggregate
  Heterogeneous Confinement.

  In the finite heterogeneous local-decay model `M : DecayModel ι`:
  * `emission M 0 = 1`;
  * `-I'(0) = λ̄ = ∑ i, w_i λ_i` and the initial logarithmic slope is `-λ̄`;
  * `I''(0) = ∑ i, w_i λ_i²`;
  * `I''(0)I(0) - (I'(0))² = ∑ i, w_i (λ_i - λ̄)² = Var_w(λ)`;
  * `I''(0)I(0) - (I'(0))² ≥ 0`, with strict inequality iff at least two
    environments have distinct decay rates.

  The criterion establishes a curvature signature of rate heterogeneity only.
  It does not prove that heterogeneity arises from amorphous packing, defects,
  multiple chemical species, or any particular AIE mechanism.
-/
import Proofs.Basic

noncomputable section

open Classical
open scoped BigOperators

namespace AIEHET

/-- Normalized initial emission: `I(0) = 1`. -/
theorem initial_emission_normalization {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    emission M 0 = 1 :=
  emission_zero M

/-- Initial slope identity: `I'(0) = -λ̄`. -/
theorem initial_log_slope {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    -initialSlope M = meanRate M :=
  neg_initialSlope_eq_meanRate M

/-- Initial logarithmic slope identity:
    `-I'(0)/I(0) = -I'(0) = λ̄`. -/
theorem initial_log_derivative {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    -(deriv (emission M) 0 / emission M 0) = meanRate M := by
  rw [emission_zero, div_one]
  exact neg_initialSlope_eq_meanRate M

/-- Initial second-derivative identity: `I''(0) = ∑ i, w_i λ_i²`. -/
theorem initial_second_derivative {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    initialCurvature M = secondMoment M :=
  initialCurvature_eq M

/-- Curvature-variance identity of the card:
    `I''(0)I(0) - (I'(0))² = Var_w(λ) = ∑ i, w_i (λ_i - λ̄)²`. -/
theorem curvature_variance_identity {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    initialCurvature M * emission M 0 - (initialSlope M) ^ 2 =
      weightedVariance M :=
  curvatureInvariant_eq_weightedVariance M

/-- Nonnegativity of the curvature invariant:
    `I''(0)I(0) - (I'(0))² ≥ 0`. -/
theorem curvature_nonnegative {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    0 ≤ initialCurvature M * emission M 0 - (initialSlope M) ^ 2 := by
  change 0 ≤ curvatureInvariant M
  exact curvatureInvariant_nonneg M

/-- Strict variance criterion:
    `0 < I''(0)I(0) - (I'(0))²` iff at least two environments have distinct
    decay rates. -/
theorem curvature_strict_iff {ι : Type*} [Fintype ι]
    (M : DecayModel ι) :
    0 < initialCurvature M * emission M 0 - (initialSlope M) ^ 2 ↔
      ∃ i j : ι, M.rate i ≠ M.rate j := by
  change 0 < curvatureInvariant M ↔ ∃ i j : ι, M.rate i ≠ M.rate j
  exact curvatureInvariant_pos_iff_distinct_rates M

/-- Vanishing criterion: the curvature invariant is zero iff all environment
    decay rates coincide. -/
theorem curvature_zero_iff {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    initialCurvature M * emission M 0 - (initialSlope M) ^ 2 = 0 ↔
      ∀ i j : ι, M.rate i = M.rate j := by
  change curvatureInvariant M = 0 ↔ ∀ i j : ι, M.rate i = M.rate j
  exact curvatureInvariant_eq_zero_iff_all_equal M

/-- **Primary theorem.** Complete finite-environment statement of TH-000255:
    for any finite heterogeneous local-decay model `M : DecayModel ι`,

    1. `I(0) = 1`;
    2. `HasDerivAt (emission M) (-meanRate M) 0`, so `I'(0) = -λ̄` and the
       initial logarithmic slope `-I'(0)/I(0)` equals `λ̄`;
    3. `HasDerivAt (deriv (emission M)) (secondMoment M) 0`, so
       `I''(0) = ∑ i, w_i λ_i²`;
    4. `I''(0)I(0) - (I'(0))² = Var_w(λ) ≥ 0`;
    5. `0 < I''(0)I(0) - (I'(0))² ↔ ∃ i j, λ_i ≠ λ_j`.

    The statement is a curvature criterion for rate heterogeneity only; it
    asserts no structural or mechanistic origin of heterogeneity. -/
theorem aiehet_main {ι : Type*} [Fintype ι] (M : DecayModel ι) :
    emission M 0 = 1 ∧
    HasDerivAt (emission M) (-(meanRate M)) 0 ∧
    initialSlope M = -meanRate M ∧
    -initialSlope M = meanRate M ∧
    -(deriv (emission M) 0 / emission M 0) = meanRate M ∧
    HasDerivAt (deriv (emission M)) (secondMoment M) 0 ∧
    initialCurvature M = secondMoment M ∧
    (initialCurvature M * emission M 0 - (initialSlope M) ^ 2 =
      weightedVariance M) ∧
    0 ≤ initialCurvature M * emission M 0 - (initialSlope M) ^ 2 ∧
    (0 < initialCurvature M * emission M 0 - (initialSlope M) ^ 2 ↔
      ∃ i j : ι, M.rate i ≠ M.rate j) := by
  refine ⟨initial_emission_normalization M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_emission_zero M
  · exact initialSlope_eq M
  · exact neg_initialSlope_eq_meanRate M
  · exact initial_log_derivative M
  · exact hasDerivAt_deriv_emission_zero M
  · exact initialCurvature_eq M
  · exact curvature_variance_identity M
  · exact curvature_nonnegative M
  · exact curvature_strict_iff M

end AIEHET
