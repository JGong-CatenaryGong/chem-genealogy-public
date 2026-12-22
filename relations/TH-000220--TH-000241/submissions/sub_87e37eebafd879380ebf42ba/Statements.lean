/-
  Public statements, compatibility boundaries and non-empty witnesses for the
  formal second-moment-response coincidence between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  The shared template is only the algebraic shape
  `observable = coefficient × second-moment scale`.  The coefficient is `χ_rr`
  (an anharmonicity constant, in cm⁻¹) on the left and `C ‖b‖²` (a rate
  coefficient, in s⁻¹ per squared length) on the right; the second-moment scale
  is the ground-state squared shifted quantum number `(1/2)²` on the left and
  the environment's mean squared coordinate `∫ Q² dμ` on the right.  The two
  coefficients and the two scales are never identified.
-/
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false

namespace ChemRelation

noncomputable section

/-- **Primary relation declaration.**  Under the accepted left quartic constant
    `a` and the accepted right hypotheses `M.mu0 = 0`, `M.b ≠ 0`,
    `Γ.mean = 0`, the two interfaces instantiate the same second-moment-response
    schema, and the two main scalar instances are

    * `anharmonicZeroPoint (oneModeModel a) = χ_rr * (1/2)² = a/64`;
    * `⟨k_r⟩ = (C ‖b‖²) * ∫ Q² dμ = (C ‖b‖²) * variance`.

    The declaration also records the left zero-point formula
    `zeroPointEnergy (oneModeModel a) = 1/2 + a/64` and the nonvanishing right
    rate coefficient `C ‖b‖² ≠ 0`.  It does not assert equality of the left and
    right values. -/
theorem Result (a : ℝ) (M : HTVIB.Model ℝ) (hmu0 : M.mu0 = 0)
    (hb : M.b ≠ 0) (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    ResultStatement a M Γ ∧ M.C * ‖M.b‖ ^ 2 ≠ 0 := by
  refine ⟨result a M Γ, ?_⟩
  have hbpos : 0 < ‖M.b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  exact mul_ne_zero (ne_of_gt M.C_pos) (ne_of_gt hbpos)

/-! ## Non-empty concrete witnesses -/

/-- The main relation at the concrete left quartic constant `a = -64` and the
    right witness model / two-point environment. -/
theorem witness_Result :
    ResultStatement (-64) HTVIB.witnessModel HTVIB.twoPointEnv ∧
      HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 ≠ 0 :=
  Result (-64) HTVIB.witnessModel HTVIB.witnessModel_condonDark
    HTVIB.witnessModel_b_ne_zero HTVIB.twoPointEnv HTVIB.twoPointEnv_mean

/-- Explicit numerical values for the witness: the left anharmonic part is
    `-1`, the left coefficient is `-4`, the left ground-state second moment is
    `1/4`, the right coefficient is `1`, and the right ensemble mean over the
    two-point environment is `1`.  The signs already distinguish the two
    coefficient roles: `χ_rr = -4` while `C ‖b‖² = 1`. -/
theorem witness_values :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = -1 ∧
    VPT2.chiDiag (VPT2.oneModeModel (-64)) 0 = -4 ∧
    leftGroundSecondMoment = 1 / 4 ∧
    HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 = 1 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂HTVIB.twoPointEnv.μ) = 1 := by
  refine ⟨VPT2.oneModeModel_anharmonic_negative, ?_,
    leftGroundSecondMoment_eq, ?_, HTVIB.witness_meanRate_twoPoint⟩
  · rw [VPT2.oneModeModel_chiDiag]
    norm_num
  · norm_num [HTVIB.witnessModel]

/-! ## Compatibility boundaries / exclusion points -/

/-- The two main quantities need not agree: at `a = -64` the left anharmonic
    part is `-1`, while the right mean rate is `1` on the two-point environment
    and `0` on the Dirac environment.  This excludes a result-equivalence
    reading of the formal coincidence. -/
theorem boundary_values_need_not_agree :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = -1 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂(HTVIB.diracEnv 0).μ) = 0 ∧
    (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
      ∂HTVIB.twoPointEnv.μ) = 1 ∧
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) ≠
      (∫ q : ℝ, HTVIB.witnessModel.radiativeRate q
        ∂(HTVIB.diracEnv 0).μ) := by
  refine ⟨VPT2.oneModeModel_anharmonic_negative, HTVIB.witness_meanRate_dirac,
    HTVIB.witness_meanRate_twoPoint, ?_⟩
  rw [VPT2.oneModeModel_anharmonic_negative, HTVIB.witness_meanRate_dirac]
  norm_num

/-- No universal identification of the two main quantities holds even under
    all the declared hypotheses: the Dirac environment gives a zero right-hand
    mean while the left anharmonic part is `-1`. -/
theorem no_universal_result_equality :
    ¬ (∀ (a : ℝ) (M : HTVIB.Model ℝ), M.mu0 = 0 → M.b ≠ 0 →
        ∀ (Γ : HTVIB.Environment), Γ.mean = 0 →
          VPT2.anharmonicZeroPoint (VPT2.oneModeModel a) =
            ∫ q : ℝ, M.radiativeRate q ∂Γ.μ) := by
  intro h
  have hw := h (-64) HTVIB.witnessModel HTVIB.witnessModel_condonDark
    HTVIB.witnessModel_b_ne_zero (HTVIB.diracEnv 0) (HTVIB.diracEnv_mean 0)
  rw [VPT2.oneModeModel_anharmonic_negative, HTVIB.witness_meanRate_dirac] at hw
  norm_num at hw

/-- Candidate bridge B2 (coefficient identification `χ_rr = C ‖b‖²`) is
    excluded: at `a = 0` the left coefficient is `0`, while the right witness
    model has `C ‖b‖² = 1`. -/
theorem coefficient_identification_fails :
    ¬ (∀ (a : ℝ) (M : HTVIB.Model ℝ),
        VPT2.chiDiag (VPT2.oneModeModel a) 0 = M.C * ‖M.b‖ ^ 2) := by
  intro h
  have h1 := h 0 HTVIB.witnessModel
  rw [VPT2.oneModeModel_chiDiag 0] at h1
  have h2 : HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 = 1 := by
    norm_num [HTVIB.witnessModel]
  rw [h2] at h1
  norm_num at h1

/-- Candidate bridge B3 (second-moment scale identification
    `(1/2)² = variance`) is excluded: the Dirac environment at `0` has variance
    `0`, while the left ground-state second moment is `1/4`. -/
theorem scale_identification_fails :
    ¬ (∀ Γ : HTVIB.Environment, leftGroundSecondMoment = Γ.variance) := by
  intro h
  have h1 := h (HTVIB.diracEnv 0)
  rw [HTVIB.diracEnv_variance 0] at h1
  rw [leftGroundSecondMoment_eq] at h1
  norm_num at h1

/-- The left scalar depends on the quartic constant `a` while the right scalar
    depends on the environment variance at fixed electronic model.  These are
    two different scale parameters, not one shared parameter. -/
theorem boundary_different_parameter_dependences :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = -1 ∧
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel 64) = 1 ∧
    (HTVIB.diracEnv 0).variance ≠ HTVIB.twoPointEnv.variance := by
  refine ⟨VPT2.oneModeModel_anharmonic_negative,
    VPT2.oneModeModel_anharmonic_positive, ?_⟩
  exact HTVIB.witness_variance_distinction.1

end

end ChemRelation
