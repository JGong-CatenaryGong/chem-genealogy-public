/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000241
  title: Herzberg–Teller Non-Condon Radiative Activation of a Dark State
  version: 1
  submission_id: sub_ca2fc0ee610fce912e000e27
  repo_commit: ca2e30f185270727acc16bf7a4814441310add38
  Source modules copied: Definitions.lean, Statements.lean, Proofs/Witness.lean
  Local source imports removed so both interfaces can be imported together.
  Right theory: Herzberg–Teller Non-Condon Radiative Activation of a Dark State (TH-000241).
-/

import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- ===== copied from accepted module: Definitions.lean ===== -/
/-
Definitions for TH-000241:
Herzberg–Teller Non-Condon Radiative Activation of a Dark State.

The electronic transition-dipole vector is truncated at first order in one
active nuclear coordinate `Q`:

  μ(Q) = μ₀ + Q • b + O(Q²),

and the omitted `O(Q²)` remainder is outside the first-order model.  The
radiative rate is taken proportional to the squared norm of the truncated
dipole, with a fixed proportionality constant `C > 0`.  A Condon-dark state is
one for which the zero-displacement dipole `μ₀` vanishes.

The environment of the nuclear coordinate is represented as a probability
measure on `ℝ` with finite first and second moments; its mean and variance are
the corresponding Bochner integrals.  These definitions are local to this
artifact, while the unit-convention records reuse `ChemLean.Kernel.Units`.
-/

namespace HTVIB

open MeasureTheory

noncomputable section

/-- Convention record for the active nuclear coordinate `Q`. -/
def nuclearCoordinateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "Q"
    unit := "coherent-SI length unit"
    reference := "single active nuclear coordinate for the first-order Herzberg–Teller truncation" }

/-- Convention record for the first-order radiative rate `k_r`. -/
def radiativeRateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k_r"
    unit := "s⁻¹"
    reference := "fixed electronic states and fixed proportionality constant C > 0" }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed electronic states are represented by the first-order transition-dipole
parameters `(μ₀, b)` and the fixed positive proportionality constant `C`.  No
electronic-state energies, mixing angles, or nonradiative channels are part of
this interface. -/
structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  C : ℝ
  C_pos : 0 < C
  mu0 : E
  b : E

namespace Model

/-- First-order (Condon plus linear Herzberg–Teller) truncated transition dipole
`μ(Q) = μ₀ + Q • b`; the `O(Q²)` remainder is not represented. -/
def truncatedDipole (M : Model E) (Q : ℝ) : E :=
  M.mu0 + Q • M.b

/-- First-order radiative rate `k_r(Q) = C ‖μ(Q)‖²`. -/
def radiativeRate (M : Model E) (Q : ℝ) : ℝ :=
  M.C * ‖M.truncatedDipole Q‖ ^ 2

/-- The Condon-dark condition `μ₀ = 0`. -/
def IsCondonDark (M : Model E) : Prop :=
  M.mu0 = 0

end Model

/-- A nuclear-coordinate environment: a probability measure on `ℝ` with
integrable first and second moments.  The square-integrability field is the
explicit finite-variance condition needed for the ensemble average. -/
structure Environment where
  μ : Measure ℝ
  isProbability : IsProbabilityMeasure μ
  mean_integrable : Integrable (fun q : ℝ => q) μ
  sq_integrable : Integrable (fun q : ℝ => q ^ 2) μ

namespace Environment

/-- Mean of the nuclear coordinate, `⟨Q⟩ = ∫ q dμ`. -/
def mean (Γ : Environment) : ℝ :=
  ∫ q, q ∂Γ.μ

/-- Variance of the nuclear coordinate, `σ² = ∫ (q - ⟨Q⟩)² dμ`. -/
def variance (Γ : Environment) : ℝ :=
  ∫ q, (q - Γ.mean) ^ 2 ∂Γ.μ

end Environment

end

end HTVIB

/- ===== copied from accepted module: Statements.lean ===== -/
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

/- ===== copied from accepted module: Proofs/Witness.lean ===== -/
/-
Concrete non-vacuity witnesses for TH-000241.

The electronic vector space is taken to be `ℝ` with `C = 1`, `μ₀ = 0`, and
`b = 1`.  For the environment we use the Dirac measure at `0` (mean `0`,
variance `0`) and the symmetric two-point probability measure on `{-1, 1}`
(mean `0`, variance `1`).  The witness checks the pointwise activation law,
the ensemble formula `⟨k_r⟩ = C ‖b‖² σ²`, and the variance-distinction theorem
on explicit models.
-/

namespace HTVIB

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The concrete Condon-dark model `C = 1`, `μ₀ = 0`, `b = 1` in `E = ℝ`. -/
def witnessModel : Model ℝ where
  C := 1
  C_pos := by norm_num
  mu0 := 0
  b := 1

theorem witnessModel_condonDark : witnessModel.mu0 = 0 := rfl

theorem witnessModel_b_ne_zero : witnessModel.b ≠ 0 := by
  simp [witnessModel]

theorem witness_rate_values :
    witnessModel.radiativeRate 0 = 0 ∧ witnessModel.radiativeRate 1 = 1 ∧
      0 < witnessModel.radiativeRate 1 := by
  have h0 : witnessModel.radiativeRate 0 = 0 := by
    rw [rate_of_condonDark witnessModel witnessModel_condonDark 0]
    norm_num [witnessModel]
  have h1 : witnessModel.radiativeRate 1 = 1 := by
    rw [rate_of_condonDark witnessModel witnessModel_condonDark 1]
    norm_num [witnessModel]
  have hpos : 0 < witnessModel.radiativeRate 1 :=
    rate_pos_of_condonDark witnessModel witnessModel_condonDark
      witnessModel_b_ne_zero (by norm_num : (1 : ℝ) ≠ 0)
  exact ⟨h0, h1, hpos⟩

theorem witness_pointwise_activation :
    witnessModel.IsCondonDark ∧ witnessModel.b ≠ 0 ∧
      0 < witnessModel.radiativeRate 1 := by
  exact ⟨witnessModel_condonDark, witnessModel_b_ne_zero, witness_rate_values.2.2⟩

/-- The Dirac probability measure at a real point. -/
def diracEnv (x : ℝ) : Environment where
  μ := Measure.dirac x
  isProbability := inferInstance
  mean_integrable := integrable_dirac (a := x) (by simp)
  sq_integrable := integrable_dirac (a := x) (by simp)

theorem diracEnv_mean (x : ℝ) : (diracEnv x).mean = x := by
  unfold Environment.mean
  simp [diracEnv]

theorem diracEnv_variance (x : ℝ) : (diracEnv x).variance = 0 := by
  unfold Environment.variance
  rw [diracEnv_mean x]
  change ∫ q, (q - x) ^ 2 ∂Measure.dirac x = 0
  simp

/-- The symmetric two-point probability measure on `{-1, 1}`. -/
def twoPointMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance twoPointMeasure_isProbability : IsProbabilityMeasure twoPointMeasure where
  measure_univ := by
    simp only [twoPointMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    have h : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.coe_div (p := 1) (r := 2) (by norm_num : (2 : ℝ≥0) ≠ 0)).symm
    rw [h, ← ENNReal.coe_add, ← ENNReal.coe_one]
    norm_num

lemma integrable_twoPoint (f : ℝ → ℝ) : Integrable f twoPointMeasure := by
  unfold twoPointMeasure
  apply Integrable.add_measure
  · exact (integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num)

lemma integral_twoPoint (f : ℝ → ℝ) :
    ∫ q, f q ∂twoPointMeasure = (1 / 2) * f (-1) + (1 / 2) * f 1 := by
  unfold twoPointMeasure
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
    (integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
  norm_num [integral_dirac]

/-- The symmetric two-point environment. -/
def twoPointEnv : Environment where
  μ := twoPointMeasure
  isProbability := twoPointMeasure_isProbability
  mean_integrable := integrable_twoPoint (fun q : ℝ => q)
  sq_integrable := integrable_twoPoint (fun q : ℝ => q ^ 2)

theorem twoPointEnv_mean : twoPointEnv.mean = 0 := by
  unfold Environment.mean
  change ∫ q, q ∂twoPointMeasure = 0
  rw [integral_twoPoint (fun q : ℝ => q)]
  norm_num

theorem twoPointEnv_variance : twoPointEnv.variance = 1 := by
  unfold Environment.variance
  rw [twoPointEnv_mean]
  have hfun : (fun q : ℝ => (q - 0) ^ 2) = (fun q : ℝ => q ^ 2) := by
    funext q
    simp
  change ∫ q, (q - 0) ^ 2 ∂twoPointMeasure = 1
  rw [hfun, integral_twoPoint (fun q : ℝ => q ^ 2)]
  norm_num

theorem witness_meanRate_dirac :
    ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ = 0 := by
  rw [meanRate_eq_variance witnessModel witnessModel_condonDark (diracEnv 0)
    (diracEnv_mean 0), diracEnv_variance 0]
  norm_num [witnessModel]

theorem witness_meanRate_twoPoint :
    ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ = 1 := by
  rw [meanRate_eq_variance witnessModel witnessModel_condonDark twoPointEnv
    twoPointEnv_mean, twoPointEnv_variance]
  norm_num [witnessModel]

theorem witness_variance_distinction :
    (diracEnv 0).variance ≠ twoPointEnv.variance ∧
      ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ ≠
        ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ := by
  constructor
  · rw [diracEnv_variance 0, twoPointEnv_variance]
    norm_num
  · rw [witness_meanRate_dirac, witness_meanRate_twoPoint]
    norm_num

/-- The general variance-distinction theorem applied to the concrete witness. -/
theorem witness_main_theorem_instance :
    ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ ≠
      ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ :=
  meanRate_ne_of_variance_ne witnessModel witnessModel_condonDark
    witnessModel_b_ne_zero (diracEnv 0) twoPointEnv (diracEnv_mean 0)
    twoPointEnv_mean
    (by rw [diracEnv_variance 0, twoPointEnv_variance]; norm_num)

/-- Bundled non-vacuity witness for the pointwise and ensemble conclusions. -/
theorem witness_bundle :
    witnessModel.IsCondonDark ∧ witnessModel.b ≠ 0 ∧
      (diracEnv 0).mean = 0 ∧ twoPointEnv.mean = 0 ∧
      (diracEnv 0).variance = 0 ∧ twoPointEnv.variance = 1 ∧
      witnessModel.radiativeRate 1 = 1 ∧
      ∫ q, witnessModel.radiativeRate q ∂(diracEnv 0).μ = 0 ∧
      ∫ q, witnessModel.radiativeRate q ∂twoPointEnv.μ = 1 := by
  refine ⟨witnessModel_condonDark, witnessModel_b_ne_zero, diracEnv_mean 0,
    twoPointEnv_mean, diracEnv_variance 0, twoPointEnv_variance,
    witness_rate_values.2.1, witness_meanRate_dirac, witness_meanRate_twoPoint⟩

end

end HTVIB
