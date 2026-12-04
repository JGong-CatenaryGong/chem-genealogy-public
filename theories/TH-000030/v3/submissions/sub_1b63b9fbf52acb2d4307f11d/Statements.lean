/-
  Theory TH-000030 — Hammond Postulate (Hammond, Hammond 假说)
  Statements module: the card-level results.

  Theory Card (statement_en): For the parabolic Hammond model with λ>0 and
  reaction coordinate parameter x, define q‡(x)=(λ-x)/(2λ).  Then for
  x₁<x₂ one has q‡(x₂)<q‡(x₁), so a larger driving force places the
  transition state closer to the reactant side.  The statement is a
  monotonicity result for the declared parabolic model; it does not
  establish Hammond behavior for every reaction or replace a full
  transition-state calculation.

  理论卡（statement_zh）：对 λ>0 的抛物线 Hammond 模型，定义过渡态坐标
  q‡(x)=(λ−x)/(2λ)。若 x₁<x₂，则 q‡(x₂)<q‡(x₁)，即较大驱动力使过渡态
  更靠近反应物一侧。该结论是所声明抛物线模型的单调性结果，并不为所有
  反应建立 Hammond 行为，也不替代完整的过渡态计算。

  The statements below are the formal counterparts:

  * `hammondMonotone` — the pointwise card statement, with `λ > 0` and
    `x₁ < x₂` as explicit hypotheses;
  * `hammondMonotone_all` — the family-level form: for a fixed positive
    curvature the coordinate is strictly decreasing in the driving force;
  * `hammondMonotone_witness` and `qDagger_one_one_lt_qDagger_one_zero` —
    concrete witnesses showing the strict decrease is actually attained,
    so the monotonicity theorem is not vacuous.

  All results are conditional only on the card's `λ > 0` (plus `x₁ < x₂`
  where the card compares two driving forces).  No assumption is hidden in
  a structure or typeclass.
-/
import Proofs

/-! # Card-level theorems for the Hammond Postulate -/

namespace Hammond

/-- **The card's monotonicity statement.**  For the parabolic Hammond
model with `0 < lam`, if `x₁ < x₂` then the transition-state coordinate
moves toward the reactant side:
`qDagger lam x₂ < qDagger lam x₁`. -/
theorem hammondMonotone {lam x₁ x₂ : ℝ} (hlam : 0 < lam) (h : x₁ < x₂) :
    qDagger lam x₂ < qDagger lam x₁ := by
  have h2lam : 0 < 2 * lam := by linarith
  have hsub : (x₁ - x₂) / (2 * lam) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h2lam
  have hdiff : qDagger lam x₂ - qDagger lam x₁ < 0 := by
    rw [qDagger_sub lam x₁ x₂]
    exact hsub
  linarith

/-- Family-level form: for a fixed positive curvature `lam`, the
transition-state coordinate is strictly decreasing in the driving force.
This is the universal quantifier form convenient for relation analysis. -/
theorem hammondMonotone_all {lam : ℝ} (hlam : 0 < lam) :
    ∀ x₁ x₂ : ℝ, x₁ < x₂ → qDagger lam x₂ < qDagger lam x₁ := by
  intro x₁ x₂ h
  exact hammondMonotone hlam h

/-- Non-vacuity witness: the strict decrease is actually attained at the
concrete instance `lam = 1`, `x₁ = 0`, `x₂ = 1` (where
`qDagger 1 1 = 0 < 1/2 = qDagger 1 0`). -/
theorem hammondMonotone_witness :
    ∃ lam x₁ x₂ : ℝ, 0 < lam ∧ x₁ < x₂ ∧ qDagger lam x₂ < qDagger lam x₁ := by
  refine ⟨1, 0, 1, by norm_num, by norm_num, ?_⟩
  norm_num [qDagger]

/-- Concrete evaluation used as a nontriviality check:
`qDagger 1 1 < qDagger 1 0` is `0 < 1/2`. -/
theorem qDagger_one_one_lt_qDagger_one_zero :
    qDagger 1 1 < qDagger 1 0 := by
  norm_num [qDagger]

end Hammond
