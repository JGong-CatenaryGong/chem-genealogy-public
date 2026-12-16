/-
Statements and proofs for TH-000241:
Herzberg–Teller Non-Condon Radiative Activation of a Dark State.

The artifact proves, for a fixed first-order transition-dipole model:

* the Condon-dark first-order rate formula `k_r(Q) = C ‖b‖² Q²`;
* pointwise radiative activation: `b ≠ 0` and `Q ≠ 0` imply `k_r(Q) > 0`;
* the ensemble formula `⟨k_r⟩ = C ‖b‖² σ²` for a zero-mean environment;
* for two environments sharing the same electronic model, different variances
  give different mean radiative rates.

Higher-order non-Condon terms, electronic-state mixing beyond the single
effective vector `b`, and nonradiative rates are outside this artifact.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

namespace HTVIB

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

/-! ## First-order Condon-dark rate -/

/-- In the Condon-dark case the truncated transition dipole is exactly `Q • b`. -/
theorem dipole_of_condonDark (M : Model E) (h : M.mu0 = 0) (Q : ℝ) :
    M.truncatedDipole Q = Q • M.b := by
  simp [Model.truncatedDipole, h]

/-- Condon-dark first-order radiative rate
`k_r(Q) = C ‖b‖² Q²`. -/
theorem rate_of_condonDark (M : Model E) (h : M.mu0 = 0) (Q : ℝ) :
    M.radiativeRate Q = M.C * ‖M.b‖ ^ 2 * Q ^ 2 := by
  unfold Model.radiativeRate
  rw [dipole_of_condonDark M h Q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Pointwise Herzberg–Teller activation: with `μ₀ = 0`, a nonzero derivative
`b` and a nonzero displacement `Q` make the first-order rate strictly positive. -/
theorem rate_pos_of_condonDark (M : Model E) (h : M.mu0 = 0) (hb : M.b ≠ 0)
    {Q : ℝ} (hQ : Q ≠ 0) : 0 < M.radiativeRate Q := by
  rw [rate_of_condonDark M h Q]
  have hbpos : 0 < ‖M.b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have hQpos : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
  exact mul_pos (mul_pos M.C_pos hbpos) hQpos

/-! ## Ensemble average over the nuclear coordinate -/

/-- For a zero-mean environment the variance defined by the centred square
`∫ (q - mean)² dμ` is the second moment `∫ q² dμ`. -/
theorem variance_eq_secondMoment (Γ : Environment) (hmean : Γ.mean = 0) :
    Γ.variance = ∫ q, q ^ 2 ∂Γ.μ := by
  unfold Environment.variance
  have hfun : (fun q : ℝ => (q - Γ.mean) ^ 2) = (fun q : ℝ => q ^ 2) := by
    funext q
    rw [hmean]
    simp
  rw [hfun]

/-- Ensemble form of the first-order rate:
`⟨k_r⟩ = C ‖b‖² σ²` for a zero-mean environment with variance `σ²`. -/
theorem meanRate_eq_variance (M : Model E) (h : M.mu0 = 0) (Γ : Environment)
    (hmean : Γ.mean = 0) :
    ∫ q, M.radiativeRate q ∂Γ.μ = M.C * ‖M.b‖ ^ 2 * Γ.variance := by
  have hrate : (fun q : ℝ => M.radiativeRate q) =
      (fun q : ℝ => M.C * ‖M.b‖ ^ 2 * q ^ 2) := by
    funext q
    rw [rate_of_condonDark M h q]
  rw [hrate, integral_const_mul]
  rw [← variance_eq_secondMoment Γ hmean]

/-- Two environments sharing the same electronic model have different mean
radiative rates whenever their variances differ. -/
theorem meanRate_ne_of_variance_ne (M : Model E) (h : M.mu0 = 0) (hb : M.b ≠ 0)
    (Γ₁ Γ₂ : Environment) (hmean₁ : Γ₁.mean = 0) (hmean₂ : Γ₂.mean = 0)
    (hvar : Γ₁.variance ≠ Γ₂.variance) :
    ∫ q, M.radiativeRate q ∂Γ₁.μ ≠ ∫ q, M.radiativeRate q ∂Γ₂.μ := by
  rw [meanRate_eq_variance M h Γ₁ hmean₁, meanRate_eq_variance M h Γ₂ hmean₂]
  have hbpos : 0 < ‖M.b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have hcoef : M.C * ‖M.b‖ ^ 2 ≠ 0 :=
    mul_ne_zero (ne_of_gt M.C_pos) (ne_of_gt hbpos)
  intro heq
  exact hvar (mul_left_cancel₀ hcoef heq)

/-- Explicit `σ²` form of the ensemble formula. -/
theorem meanRate_eq_sigmaSq (M : Model E) (h : M.mu0 = 0) (Γ : Environment)
    (hmean : Γ.mean = 0) {σ : ℝ} (hσ : Γ.variance = σ ^ 2) :
    ∫ q, M.radiativeRate q ∂Γ.μ = M.C * ‖M.b‖ ^ 2 * σ ^ 2 := by
  rw [meanRate_eq_variance M h Γ hmean, hσ]

/-- Explicit `σ₁² ≠ σ₂²` form of the variance-distinction result. -/
theorem meanRate_ne_of_sigmaSq_ne (M : Model E) (h : M.mu0 = 0) (hb : M.b ≠ 0)
    (Γ₁ Γ₂ : Environment) (hmean₁ : Γ₁.mean = 0) (hmean₂ : Γ₂.mean = 0)
    {σ₁ σ₂ : ℝ} (hσ₁ : Γ₁.variance = σ₁ ^ 2) (hσ₂ : Γ₂.variance = σ₂ ^ 2)
    (hσ : σ₁ ^ 2 ≠ σ₂ ^ 2) :
    ∫ q, M.radiativeRate q ∂Γ₁.μ ≠ ∫ q, M.radiativeRate q ∂Γ₂.μ := by
  refine meanRate_ne_of_variance_ne M h hb Γ₁ Γ₂ hmean₁ hmean₂ ?_
  rw [hσ₁, hσ₂]
  exact hσ

end

end HTVIB
