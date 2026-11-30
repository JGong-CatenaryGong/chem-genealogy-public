/-
  Theory TH-000046 — Avrami Equation (Avrami 相变动力学方程)
  Statements module: the reported statement, its uniqueness, and the
  required non-triviality checks.

  Reported statement (statement_en):
  $X(t) = 1 - \exp(-k t^n)$, where $X(t)$ is the transformed fraction,
  $k$ is a rate constant, and $n$ is the Avrami exponent.

  Formalization discipline applied:
  * The equation is stated exactly as reported, with quantifiers over
    all $k, n, t \in \mathbb{R}$ and no added or removed hypotheses.
  * Because the card supplies no mechanism premises, the equation is
    formalized as the reported constitutive model; no physical derivation
    from nucleation-and-growth is claimed (see report.json, premise_gap).
-/
import Mathlib
import Definitions

namespace Avrami

/-! ### Main reported statement (TH-000046) -/

/-- **Main statement of TH-000046.** The Avrami transformed fraction satisfies
$X(t) = 1 - \exp(-k t^n)$ for all $k, n, t \in \mathbb{R}$; no hypothesis is
added beyond the Theory Card. -/
theorem transformedFraction_eq (k n t : ℝ) :
    transformedFraction k n t = 1 - Real.exp (-(k * t ^ n)) :=
  rfl

/-- The Avrami model curve itself follows the Avrami law. -/
theorem followsAvrami_transformedFraction (k n : ℝ) :
    FollowsAvrami (transformedFraction k n) k n :=
  fun _ => rfl

/-! ### The reported law is a definite model, not an empty condition -/

/-- The Avrami law pins the transformed fraction down completely:
`FollowsAvrami X k n` holds exactly when $X = $ `transformedFraction k n`. -/
theorem followsAvrami_iff (X : ℝ → ℝ) (k n : ℝ) :
    FollowsAvrami X k n ↔ X = transformedFraction k n := by
  constructor
  · intro h
    funext t
    exact h t
  · intro h t
    simp only [h, transformedFraction]

/-- Two transformed-fraction curves following the Avrami law with the same
parameters coincide. -/
theorem followsAvrami_unique {X₁ X₂ : ℝ → ℝ} {k n : ℝ}
    (h₁ : FollowsAvrami X₁ k n) (h₂ : FollowsAvrami X₂ k n) : X₁ = X₂ := by
  rw [(followsAvrami_iff X₁ k n).mp h₁, (followsAvrami_iff X₂ k n).mp h₂]

/-! ### Non-triviality checks (formalization discipline, item 6) -/

/-- The Avrami model class is inhabited with non-degenerate parameters:
witness $k = n = 1$ and $X = $ `transformedFraction 1 1`. -/
theorem nontrivial_model_inhabited :
    ∃ X : ℝ → ℝ, ∃ k n : ℝ, 0 < k ∧ 0 < n ∧ FollowsAvrami X k n :=
  ⟨transformedFraction 1 1, 1, 1, zero_lt_one, zero_lt_one,
    followsAvrami_transformedFraction 1 1⟩

/-- For $k > 0$ and $n > 0$ the model starts untransformed, $X(0) = 0$, while
$0 < X(1) < 1$: the curve is neither constantly $0$ nor constantly $1$. -/
theorem nontrivial_values {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    transformedFraction k n 0 = 0
      ∧ 0 < transformedFraction k n 1
      ∧ transformedFraction k n 1 < 1 := by
  have h0 : transformedFraction k n 0 = 0 := by
    simp only [transformedFraction, Real.zero_rpow (by linarith : n ≠ 0),
      mul_zero, neg_zero, Real.exp_zero, sub_self]
  have hlt : Real.exp (-k) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_strictMono (by linarith)
  have hpos := Real.exp_pos (-k)
  refine ⟨h0, ?_, ?_⟩
  · simp only [transformedFraction, Real.one_rpow n, mul_one]
    linarith
  · simp only [transformedFraction, Real.one_rpow n, mul_one]
    linarith

end Avrami
