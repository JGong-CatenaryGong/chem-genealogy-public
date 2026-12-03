/-
  Theory TH-000024 — Bell–Evans–Polanyi Relation (Bell–Evans–Polanyi 关系)
  Statements module: the results claimed by the Theory Card.

  Theory Card (statement_zh): 对 λ>0 和对称反应能区间 [−w,w] 中的 x，设活化能
  E_a(x)=(λ−x)²/(4λ)，BEP 直线为 L(x)=λ/4−x/2。对 w≥0、tol>0，偏差
  |E_a(x)−L(x)| 在整个区间上不超过 tol，当且仅当 w≤2 sqrt(λ·tol)。该结论针对
  代数抛物线模型和所声明区间，不声称所有反应具有统一 BEP 斜率，也不包含取代基效应。

  Theory Card (statement_en): For λ>0 and x in a symmetric reaction-energy interval
  [-w,w], let the activation energy be E_a(x)=(λ-x)²/(4λ) and the BEP line be
  L(x)=λ/4-x/2. For w≥0 and tol>0, the deviation |E_a(x)-L(x)| is at most tol on the
  whole interval if and only if w≤2 sqrt(λ tol). The result concerns the algebraic
  parabolic model and the declared interval; it does not assert a universal BEP slope
  for all reactions or account for substituent-specific effects.

  Results:
  * `deviation_bound_iff_radius` — primary result: for `λ > 0`, `tol > 0` and
    `w ≥ 0`, the deviation `|E_a(x) − L(x)|` is at most `tol` on all of `[−w, w]`
    if and only if `w ≤ 2 sqrt(λ·tol)`;
  * `windowConforms_iff_radius` (in `Proofs.Algebra`) — the same criterion in the
    `WindowConforms` predicate;
  * `windowConforms_iff_maxDeviation_le` and `maxDeviation_le_iff_radius` — the two
    algebraic reductions (endpoint bound, square-root equivalence);
  * `windowConforms_at_radius` — the radius is attained, so the criterion is sharp;
  * `windowConforms_mono`, `windowConforms_zero`, `not_windowConforms_of_radius_lt`
    — window monotonicity and degenerate/strict forms;
  * concrete non-triviality witnesses in `BEP.Examples`.

  The card explicitly does not claim a universal BEP slope over all reactions or any
  substituent-specific effect. Those boundaries are reported in `report.json`
  (`premise_gaps`, `limitations`) and are not encoded as hypotheses of the algebraic
  results. No physical bridge premise is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace BEP

/-- 主定理（中文）：设 `λ > 0`、`tol > 0`、`w ≥ 0`。则偏差
`|E_a(x) − L(x)|` 在整个对称区间 `[−w, w]` 上不超过 `tol`，当且仅当
`w ≤ 2 sqrt(λ·tol)`。其中 `E_a(x) = (λ−x)²/(4λ)`，`L(x) = λ/4 − x/2`。

Primary theorem: for `λ > 0`, `tol > 0` and `w ≥ 0`, the deviation
`|E_a(x) - L(x)|` is at most `tol` on the whole symmetric interval `[-w, w]` if
and only if `w ≤ 2 sqrt(λ·tol)`, where `E_a(x) = (λ-x)²/(4λ)` and
`L(x) = λ/4 - x/2`. -/
theorem deviation_bound_iff_radius {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) :
    (∀ x ∈ Set.Icc (-w) w, |activationEnergy lam x - bepLine lam x| ≤ tol) ↔
      w ≤ 2 * Real.sqrt (lam * tol) := by
  have h := windowConforms_iff_radius (lam := lam) (tol := tol) (w := w)
    hlam htol hw
  simpa [WindowConforms, bepDeviation, bepDefect, bepRadius] using h

namespace Examples

/-! ## Concrete non-triviality witnesses -/

/-- 中文：取 `λ = 2`、`x = 1`，活化能为 `1/8`，BEP 直线为 `0`，偏差为
`1/8`，是非零非平凡值。

English: for `λ = 2` and `x = 1`, the activation energy is `1/8`, the BEP line is
`0`, and the deviation is `1/8`, a nontrivial nonzero value. -/
theorem example_deviation_value :
    |activationEnergy 2 1 - bepLine 2 1| = 1 / 8 := by
  norm_num [activationEnergy, bepLine]

/-- 中文：取 `λ = 3`、`x = 0`，活化能与 BEP 直线都为 `3/4`，偏差为零，
验证热中性点处相切。

English: for `λ = 3` and `x = 0`, both the activation energy and the BEP line
equal `3/4`, so the deviation is zero, verifying tangency at thermoneutrality. -/
theorem example_deviation_zero :
    |activationEnergy 3 0 - bepLine 3 0| = 0 := by
  norm_num [activationEnergy, bepLine]

/-- 中文：取 `λ = 1`、`tol = 1`、`w = 2 = 2 sqrt(λ·tol)`，容差在整个区间
`[−2, 2]` 上成立；该实例达到半径上界，说明判据是精确的。

English: for `λ = 1`, `tol = 1` and `w = 2 = 2 sqrt(λ·tol)`, the tolerance holds
on the whole interval `[-2, 2]`; this instance attains the radius bound and shows
that the criterion is sharp. -/
theorem example_radius_attained :
    ∀ x ∈ Set.Icc (-(2 : ℝ)) 2,
      |activationEnergy 1 x - bepLine 1 x| ≤ 1 := by
  have h := (deviation_bound_iff_radius (lam := 1) (tol := 1) (w := 2)
    (by norm_num) (by norm_num) (by norm_num)).mpr ?_
  · simpa using h
  · norm_num [Real.sqrt_one]

/-- 中文：同一实例的端点 `x = 2` 处偏差恰为 `1`，等于容差：
`[−2, 2]` 上的最大偏差确实取到 `w²/(4λ) = 1`。

English: at the endpoint `x = 2` of the same instance the deviation is exactly
`1`, equal to the tolerance: the maximal deviation on `[-2, 2]` is indeed
`w²/(4λ) = 1`. -/
theorem example_endpoint_attained :
    (2 : ℝ) ∈ Set.Icc (-(2 : ℝ)) 2 ∧
      |activationEnergy 1 2 - bepLine 1 2| = 1 := by
  constructor
  · norm_num
  · norm_num [activationEnergy, bepLine]

/-- 中文：取 `λ = 1`、`tol = 1`、`w = 3 > 2 sqrt(λ·tol) = 2`，端点
`x = 3` 处偏差为 `9/4 > 1`，故容差在整个区间上不成立。

English: for `λ = 1`, `tol = 1` and `w = 3 > 2 sqrt(λ·tol) = 2`, the deviation
at the endpoint `x = 3` is `9/4 > 1`, so the tolerance fails on the whole
interval. -/
theorem example_not_conforms_at_three :
    ¬ (∀ x ∈ Set.Icc (-(3 : ℝ)) 3,
        |activationEnergy 1 x - bepLine 1 x| ≤ 1) := by
  intro h
  have h3 := h 3 (by norm_num)
  have hval : |activationEnergy 1 3 - bepLine 1 3| = 9 / 4 := by
    norm_num [activationEnergy, bepLine]
  rw [hval] at h3
  norm_num at h3

/-- 中文：在 `λ = 1`、`tol = 1` 时，右端条件 `3 ≤ 2 sqrt(λ·tol) = 2` 不成立。

English: for `λ = 1` and `tol = 1`, the right-hand condition
`3 ≤ 2 sqrt(λ·tol) = 2` fails. -/
theorem example_radius_lt_three : ¬ ((3 : ℝ) ≤ 2 * Real.sqrt (1 * 1)) := by
  norm_num [Real.sqrt_one]

/-- 中文：主定理在 `λ = 1`、`tol = 1`、`w = 3` 上的实例：左端与右端同时为假，
说明等价关系在该实例上非空洞地双侧匹配。

English: instance of the primary theorem at `λ = 1`, `tol = 1`, `w = 3`: both
sides are false, so the equivalence matches nonvacuously on this instance. -/
theorem example_iff_both_false :
    ¬ (∀ x ∈ Set.Icc (-(3 : ℝ)) 3,
        |activationEnergy 1 x - bepLine 1 x| ≤ 1) ∧
      ¬ ((3 : ℝ) ≤ 2 * Real.sqrt (1 * 1)) :=
  ⟨example_not_conforms_at_three, example_radius_lt_three⟩

/-- 中文：对任意 `λ > 0`、`tol > 0`，退化窗口 `[0, 0]` 满足容差。这验证主判据在
`w = 0` 处与 `0 ≤ 2 sqrt(λ·tol)` 一致。

English: for every `λ > 0` and `tol > 0` the degenerate window `[0, 0]` conforms.
This verifies that the primary criterion at `w = 0` agrees with
`0 ≤ 2 sqrt(λ·tol)`. -/
theorem example_zero_width {lam tol : ℝ} (hlam : 0 < lam) (htol : 0 < tol) :
    ∀ x ∈ Set.Icc (-(0 : ℝ)) 0,
      |activationEnergy lam x - bepLine lam x| ≤ tol := by
  have h := windowConforms_zero hlam htol
  simpa [WindowConforms, bepDeviation, bepDefect] using h

end Examples

end BEP
