/-
  Theory TH-000030 — Hammond Postulate (Hammond, Hammond 假说)
  Proofs module: the algebra behind the monotonicity of `qDagger`.

  The only nontrivial step is the difference formula
    q‡(x₂) - q‡(x₁) = (x₁ - x₂) / (2λ),
  which is proved by `ring` over the field `ℝ`.  Positivity of `2λ` and the
  sign of the numerator then come from `linarith` together with the
  explicit hypotheses `0 < lam` and `x₁ < x₂`.
-/
import Definitions
import Mathlib.Tactic.FieldSimp

/-! # Proof infrastructure for the Hammond monotonicity -/

namespace Hammond

/-- Difference of two transition-state coordinates: for any `lam x₁ x₂`,
`qDagger lam x₂ - qDagger lam x₁ = (x₁ - x₂) / (2 * lam)`.
This is the key algebraic identity behind the strict monotonicity. -/
theorem qDagger_sub (lam x₁ x₂ : ℝ) :
    qDagger lam x₂ - qDagger lam x₁ = (x₁ - x₂) / (2 * lam) := by
  unfold qDagger
  ring

/-- Negated-driving-force symmetry: flipping the sign of the driving force
reflects the transition-state coordinate about `q = 1/2` (holds for every
`lam ≠ 0`).  This is an auxiliary identity documenting the coordinate law's
symmetry, not part of the card's monotonicity claim. -/
theorem qDagger_neg {lam x : ℝ} (hlam : lam ≠ 0) :
    qDagger lam (-x) = 1 - qDagger lam x := by
  unfold qDagger
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
  field_simp [h2lam]
  ring

end Hammond
