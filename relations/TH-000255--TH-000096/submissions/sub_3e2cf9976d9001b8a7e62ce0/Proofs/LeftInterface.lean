/-
  Accepted interface copy of TH-000255 (AIEHET): Amorphous and Disordered
  Aggregate Heterogeneous Confinement, version 1, submission
  sub_a96722dc7a3b399e50b76b60, repo commit
  b4ed158d041403e7e11df3cb41f4eb2952500e4d.

  Declaration names and signatures are copied verbatim from the accepted
  artifact modules `Definitions`, `Proofs/Basic`, `Statements`,
  `Proofs/Witness`; only the module imports are merged into one file so the
  interface can be imported next to the right interface without module-name
  collisions.  No declaration is altered.

  已接受接口副本：TH-000255（AIEHET），版本 1，提交
  sub_a96722dc7a3b399e50b76b60。声明名与签名逐字复制自已接受工件的模块
  `Definitions`、`Proofs/Basic`、`Statements`、`Proofs/Witness`；仅把模块导入合并
  到单一文件，以便与右接口一起导入而不发生模块名冲突。未改动任何声明。
  theory_no: TH-000255
  version: 1
  submission_id: sub_a96722dc7a3b399e50b76b60
  repo_commit: b4ed158d041403e7e11df3cb41f4eb2952500e4d
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-
  Definitions for TH-000255 (AIEHET): Amorphous and Disordered Aggregate
  Heterogeneous Confinement.

  Finite heterogeneous local-decay model:
    ι              finite set of local environments,
    w i > 0        positive weights with ∑ i, w i = 1,
    rate i ≥ 0     local decay rates in inverse-time units,
    emission M t = ∑ i, w i * exp(-(rate i * t))  normalized emission trace.

  Derived quantities:
    meanRate M          λ̄ = ∑ i, w i * rate i          (initial log-slope magnitude),
    secondMoment M      ∑ i, w i * (rate i)^2          (initial curvature),
    weightedVariance M  ∑ i, w i * (rate i - λ̄)^2      (rate variance),
    initialSlope M      I'(0),
    initialCurvature M  I''(0),
    curvatureInvariant  I''(0) * I(0) - (I'(0))^2.

  No structural or mechanistic origin of heterogeneity is encoded; the model
  only records a finite distribution of local decay rates.
-/

noncomputable section

open Classical
open scoped BigOperators

namespace AIEHET

/-- A finite heterogeneous local-decay model. The type `ι` is the finite set
    of local environments, `w i > 0` are positive weights summing to `1`,
    and `rate i ≥ 0` are the local decay rates in inverse-time units. -/
structure DecayModel (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i : ι, w i = 1
  rate : ι → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i

/-- Normalized emission trace `I(t) = ∑ i, w i * exp(-(rate i * t))`.
    The physical domain is `t ≥ 0`; the formula is stated on all real `t`,
    and every card claim below concerns the initial point `t = 0`. -/
def emission {ι : Type*} [Fintype ι] (M : DecayModel ι) (t : ℝ) : ℝ :=
  ∑ i : ι, M.w i * Real.exp (-(M.rate i * t))

/-- Mean local decay rate `λ̄ = ∑ i, w i * rate i`, i.e. the magnitude of the
    initial logarithmic slope. -/
def meanRate {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * M.rate i

/-- Second moment of the local decay rates `∑ i, w i * (rate i)^2`. -/
def secondMoment {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * (M.rate i) ^ 2

/-- Weighted variance of the local decay rates
    `Var_w(λ) = ∑ i, w i * (rate i - λ̄)^2`. -/
def weightedVariance {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * (M.rate i - meanRate M) ^ 2

/-- Initial derivative `I'(0)` of the normalized emission trace. -/
def initialSlope {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  deriv (emission M) 0

/-- Initial second derivative `I''(0)` of the normalized emission trace. -/
def initialCurvature {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  deriv (deriv (emission M)) 0

/-- Curvature invariant `I''(0) * I(0) - (I'(0))^2` appearing in the card. -/
def curvatureInvariant {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  initialCurvature M * emission M 0 - (initialSlope M) ^ 2

/-- Unit and reference-state convention for the finite heterogeneous decay
    model, reusing the kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def aiehetConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I(t), λ_i, w_i"
  unit := "t in seconds; λ_i in inverse seconds (s⁻¹); weights w_i and normalized emission I(t) dimensionless"
  reference := "initial time t = 0 with normalized emission I(0) = 1; finite positive weights w_i with ∑ i, w_i = 1; no thermodynamic standard state is introduced"

end AIEHET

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
