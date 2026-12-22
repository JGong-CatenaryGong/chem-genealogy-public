/-
  Proofs for the formal second-moment-response coincidence between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  Every proof is discharged from the two accepted interface copies.  The only
  cross-theory definitions are the algebraic schemas `quadraticResponse` and
  `secondMomentResponse` plus the explicit parameterisations in
  `Definitions.lean`; no coefficient or second-moment scale is identified.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

/-! ## Left instance: the one-mode anharmonic zero-point part is a
    second-moment response -/

/-- The left ground-state shifted quantum number is `1/2`. -/
theorem leftGroundShiftedNumber_eq : leftGroundShiftedNumber = 1 / 2 := rfl

/-- The left ground-state second moment of the shifted quantum number is
    `(1/2)² = 1/4`. -/
theorem leftGroundSecondMoment_eq : leftGroundSecondMoment = 1 / 4 := by
  unfold leftGroundSecondMoment leftGroundShiftedNumber
  norm_num

/-- The accepted left anharmonic zero-point theorem expresses the ground-state
    shifted-number second moment as `χ_rr * (1/2)²`. -/
theorem left_anharmonic_secondMoment (a : ℝ) :
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel a) =
      secondMomentResponse (VPT2.chiDiag (VPT2.oneModeModel a) 0)
        leftGroundSecondMoment := by
  rw [VPT2.oneModeModel_anharmonicZeroPoint, VPT2.oneModeModel_chiDiag]
  unfold secondMomentResponse leftGroundSecondMoment leftGroundShiftedNumber
  ring

/-- The left zero-point energy is the accepted one-mode formula
    `1/2 + a/64`. -/
theorem left_zeroPointEnergy (a : ℝ) :
    VPT2.zeroPointEnergy (VPT2.oneModeModel a) = 1 / 2 + a / 64 :=
  VPT2.oneModeModel_zeroPointEnergy a

/-! ## Right instance: the Condon-dark mean rate is a second-moment response -/

/-- Pointwise Condon-dark radiative rate as a quadratic response in `Q²`. -/
theorem right_rate_quadratic (M : HTVIB.Model ℝ) (hmu0 : M.mu0 = 0) (Q : ℝ) :
    M.radiativeRate Q =
      quadraticResponse (M.C * ‖M.b‖ ^ 2) Q := by
  rw [HTVIB.rate_of_condonDark M hmu0 Q]
  unfold quadraticResponse
  ring

/-- Zero-mean ensemble mean as a second-moment response in `∫ Q² dμ`. -/
theorem right_meanRate_secondMoment (M : HTVIB.Model ℝ) (hmu0 : M.mu0 = 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      secondMomentResponse (M.C * ‖M.b‖ ^ 2) (rightMeanSquare Γ) := by
  rw [HTVIB.meanRate_eq_variance M hmu0 Γ hmean,
    HTVIB.variance_eq_secondMoment Γ hmean]
  unfold secondMomentResponse rightMeanSquare
  rfl

/-- Under zero mean the right mean rate is the accepted variance form. -/
theorem right_meanRate_eq_variance (M : HTVIB.Model ℝ) (hmu0 : M.mu0 = 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      (M.C * ‖M.b‖ ^ 2) * Γ.variance :=
  HTVIB.meanRate_eq_variance M hmu0 Γ hmean

/-! ## The shared schema and the bridge premise -/

/-- The shared schema holds for every left quartic constant and every right
    model / environment: the left ground-state anharmonic part and the right
    Condon-dark zero-mean mean rate are both coefficient times a second moment. -/
theorem sharedSchema_holds (a : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : sharedSchema a M Γ :=
  ⟨left_anharmonic_secondMoment a, fun hmu0 hmean =>
    right_meanRate_secondMoment M hmu0 Γ hmean⟩

/-- **Bridge premise B1 is discharged** from the two accepted interfaces. -/
theorem bridgePremise_holds (a : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : bridgePremise a M Γ := by
  refine ⟨sharedSchema_holds a M Γ, ?_, ?_⟩
  · exact VPT2.oneModeModel_anharmonicZeroPoint a
  · intro hmu0 hmean
    exact HTVIB.meanRate_eq_variance M hmu0 Γ hmean

/-- The full formal coincidence follows for every pair of parameters and
    environments; the public `Result` adds the explicit right hypotheses. -/
theorem result (a : ℝ) (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment) :
    ResultStatement a M Γ :=
  ⟨bridgePremise_holds a M Γ, left_zeroPointEnergy a⟩

end

end ChemRelation
