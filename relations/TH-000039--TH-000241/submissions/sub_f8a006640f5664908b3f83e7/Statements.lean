/-
  Public statements, compatibility boundaries and non-empty witnesses for the
  formal quadratic-response coincidence between

    TH-000039  Stokes Shift
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  The shared template is only the algebraic shape
  `observable = coefficient × squared nuclear-displacement scale`.  The
  coefficient is `λ` (an energy curvature) on the left and `C ‖b‖²` (a rate
  coefficient) on the right; the squared scale is the fixed unit displacement
  `1²` on the left and the environment's mean squared coordinate `∫ Q² dμ` on
  the right.  The two coefficients and the two scales are never identified.
-/
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false

namespace ChemRelation

noncomputable section

/-- **Primary relation declaration.**  Under the accepted left hypothesis
    `0 < λ` and the accepted right Condon-dark / nonzero-slope / zero-mean
    hypotheses, the two interfaces instantiate the same quadratic-response
    schema, and the two main scalar instances are

    * `ΔE_Stokes = 2 * quadraticResponse λ 1`;
    * `⟨k_r⟩ = quadraticResponse (C ‖b‖²) (∫ Q² dμ)`.

    The declaration also records the left positivity, the right coefficient
    positivity, and the right `variance` form of the ensemble mean.  It does
    not assert equality of the left and right values. -/
theorem Result (lam e00 : ℝ) (hlam : 0 < lam)
    (M : HTVIB.Model ℝ) (hmu0 : M.mu0 = 0) (hb : M.b ≠ 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    ResultStatement lam e00 M Γ ∧
    0 < StokesShift.stokesShift lam e00 ∧
    0 < M.C * ‖M.b‖ ^ 2 := by
  refine ⟨result lam e00 M Γ, ?_, ?_⟩
  · exact StokesShift.stokes_shift_pos lam e00 hlam
  · have hbpos : 0 < ‖M.b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    exact mul_pos M.C_pos hbpos

/-! ## Non-empty concrete witnesses -/

/-- The main relation at the concrete left parameters `λ = 1`, `e00 = 0`, and
    the right witness model / two-point environment. -/
theorem witness_Result :
    ResultStatement 1 0 HTVIB.witnessModel HTVIB.twoPointEnv ∧
    0 < StokesShift.stokesShift 1 0 ∧
    0 < HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 :=
  Result 1 0 (by norm_num) HTVIB.witnessModel
    HTVIB.witnessModel_condonDark HTVIB.witnessModel_b_ne_zero
    HTVIB.twoPointEnv HTVIB.twoPointEnv_mean

/-- Explicit numerical values for the witness: the left shift is `2`, the left
    quadratic-response value at unit squared displacement is `1`, the right
    coefficient is `1`, and the right ensemble mean over the two-point
    environment is `1`. -/
theorem witness_values :
    StokesShift.stokesShift 1 0 = 2 ∧
    quadraticResponse 1 leftUnitSquaredScale = 1 ∧
    HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 = 1 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂HTVIB.twoPointEnv.μ) = 1 := by
  refine ⟨?_, ?_, ?_, HTVIB.witness_meanRate_twoPoint⟩
  · rw [StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  · unfold quadraticResponse leftUnitSquaredScale leftSquaredDisplacement
    norm_num
  · norm_num [HTVIB.witnessModel]

/-! ## Compatibility boundaries / exclusion points -/

/-- The two main quantities need not agree: at `λ = 1` the left Stokes shift is
    `2`, while the right mean rate is `1` on the two-point environment and `0`
    on the Dirac environment.  This excludes a result-equivalence reading of
    the formal coincidence. -/
theorem boundary_values_need_not_agree :
    StokesShift.stokesShift 1 0 = 2 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂HTVIB.twoPointEnv.μ) = 1 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂(HTVIB.diracEnv 0).μ) = 0 ∧
    StokesShift.stokesShift 1 0 ≠
      (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
        ∂HTVIB.twoPointEnv.μ) := by
  refine ⟨?_, HTVIB.witness_meanRate_twoPoint,
    HTVIB.witness_meanRate_dirac, ?_⟩
  · rw [StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  · rw [StokesShift.stokes_shift_eq_two_lambda,
      HTVIB.witness_meanRate_twoPoint]
    norm_num

/-- The left main quantity is independent of `e00`, while the right main
    quantity changes with the environment variance at fixed electronic model.
    These are two different gauge/scale parameters, not one shared parameter. -/
theorem boundary_different_parameter_dependences :
    StokesShift.stokesShift 1 0 = StokesShift.stokesShift 1 5 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂(HTVIB.diracEnv 0).μ) ≠
      (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
        ∂HTVIB.twoPointEnv.μ) ∧
    (HTVIB.diracEnv 0).variance ≠ HTVIB.twoPointEnv.variance :=
  ⟨StokesShift.stokes_shift_independent_of_e00 1 0 5,
    HTVIB.witness_variance_distinction.2,
    HTVIB.witness_variance_distinction.1⟩

/-- No universal identification of the two main quantities holds even under
    all the declared hypotheses: the Dirac environment gives a zero right-hand
    mean while the left shift is `2`. -/
theorem no_universal_result_equality :
    ¬ (∀ (lam e00 : ℝ), 0 < lam →
        ∀ (M : HTVIB.Model ℝ), M.mu0 = 0 → M.b ≠ 0 →
          ∀ (Γ : HTVIB.Environment), Γ.mean = 0 →
            StokesShift.stokesShift lam e00 =
              ∫ q : ℝ, M.radiativeRate q ∂Γ.μ) := by
  intro h
  have hw := h 1 0 (by norm_num) HTVIB.witnessModel
    HTVIB.witnessModel_condonDark HTVIB.witnessModel_b_ne_zero
    (HTVIB.diracEnv 0) (HTVIB.diracEnv_mean 0)
  rw [StokesShift.stokes_shift_eq_two_lambda 1 0,
    HTVIB.witness_meanRate_dirac] at hw
  norm_num at hw

/-- A concrete right model with zero Herzberg–Teller slope; its coefficient
    `C ‖b‖²` is `0`. -/
def zeroDerivativeModel : HTVIB.Model ℝ where
  C := 1
  C_pos := by norm_num
  mu0 := 0
  b := 0

/-- Candidate bridge B2 (coefficient identification `λ = C ‖b‖²`) is excluded:
    no such equality can hold for all models, as `zeroDerivativeModel` has
    `C ‖b‖² = 0`. -/
theorem coefficient_identification_fails :
    ¬ (∀ (lam : ℝ) (M : HTVIB.Model ℝ),
      lam = M.C * ‖M.b‖ ^ 2) := by
  intro h
  have h1 := h 1 zeroDerivativeModel
  have hM : zeroDerivativeModel.C * ‖zeroDerivativeModel.b‖ ^ 2 = 0 := by
    simp [zeroDerivativeModel]
  rw [hM] at h1
  norm_num at h1

/-- Candidate bridge B3 (scale identification `1 = variance`) is excluded:
    the Dirac environment at `0` has zero variance. -/
theorem scale_identification_fails :
    ¬ (∀ Γ : HTVIB.Environment, Γ.variance = 1) := by
  intro h
  have h1 := h (HTVIB.diracEnv 0)
  rw [HTVIB.diracEnv_variance 0] at h1
  norm_num at h1

end

end ChemRelation
