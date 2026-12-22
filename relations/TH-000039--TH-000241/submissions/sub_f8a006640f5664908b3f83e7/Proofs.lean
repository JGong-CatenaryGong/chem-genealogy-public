/-
  Proofs for the formal quadratic-response coincidence between

    TH-000039  Stokes Shift
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  Every proof is discharged from the two accepted interface copies.  The only
  cross-theory definitions are the algebraic schema `quadraticResponse` and
  the explicit parameterisations in `Definitions.lean`; no coefficient or
  displacement scale is identified.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

/-! ## Left instance: the two harmonic surfaces are quadratic responses -/

/-- Ground surface as a quadratic response in `q²`. -/
theorem left_groundSurface_quadratic (lam q : ℝ) :
    StokesShift.groundSurface lam q =
      quadraticResponse lam (leftSquaredDisplacement q) := by
  unfold StokesShift.groundSurface quadraticResponse leftSquaredDisplacement
  ring

/-- Excited surface as a quadratic response in `(q − 1)²`, plus the additive
    zero–zero offset `e00`. -/
theorem left_excitedSurface_quadratic (lam e00 q : ℝ) :
    StokesShift.excitedSurface lam e00 q =
      quadraticResponse lam (leftSquaredDisplacement (q - 1)) + e00 := by
  unfold StokesShift.excitedSurface quadraticResponse leftSquaredDisplacement
  ring

/-- The left reorganization energy is the quadratic response at the unit
    displacement squared. -/
theorem left_reorganization_quadratic (lam e00 : ℝ) :
    StokesShift.reorganizationEnergy lam e00 =
      quadraticResponse lam leftUnitSquaredScale := by
  unfold StokesShift.reorganizationEnergy
  rw [StokesShift.excitedRelaxation_eq_lam]
  unfold quadraticResponse leftUnitSquaredScale leftSquaredDisplacement
  ring

/-- The Stokes shift is twice the quadratic response at the unit displacement
    squared. -/
theorem left_stokesShift_quadratic (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 =
      2 * quadraticResponse lam leftUnitSquaredScale := by
  unfold quadraticResponse leftUnitSquaredScale leftSquaredDisplacement
  rw [StokesShift.stokes_shift_eq_two_lambda]
  ring

/-! ## Right instance: the Condon-dark rate is a quadratic response -/

/-- Pointwise Condon-dark radiative rate as a quadratic response in `Q²`. -/
theorem right_rate_quadratic (M : HTVIB.Model ℝ) (h : M.mu0 = 0) (Q : ℝ) :
    M.radiativeRate Q =
      quadraticResponse (M.C * ‖M.b‖ ^ 2) (rightSquaredDisplacement Q) := by
  rw [HTVIB.rate_of_condonDark M h Q]
  unfold quadraticResponse rightSquaredDisplacement
  ring

/-- Zero-mean ensemble mean as a quadratic response in the mean squared
    displacement `∫ Q² dμ`. -/
theorem right_meanRate_quadratic (M : HTVIB.Model ℝ) (h : M.mu0 = 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      quadraticResponse (M.C * ‖M.b‖ ^ 2) (rightMeanSquaredDisplacement Γ) := by
  rw [HTVIB.meanRate_eq_variance M h Γ hmean,
    HTVIB.variance_eq_secondMoment Γ hmean]
  unfold quadraticResponse rightMeanSquaredDisplacement rightSquaredDisplacement
  ring

/-- Under zero mean the mean squared displacement is the variance. -/
theorem right_meanRate_eq_variance (M : HTVIB.Model ℝ) (h : M.mu0 = 0)
    (Γ : HTVIB.Environment) (hmean : Γ.mean = 0) :
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      (M.C * ‖M.b‖ ^ 2) * Γ.variance :=
  HTVIB.meanRate_eq_variance M h Γ hmean

/-! ## The shared schema and the bridge premise -/

/-- The shared schema holds for every left curvature and every right model:
    left surfaces are quadratic responses in their own squared displacement,
    and the right pointwise rate is a quadratic response under the Condon-dark
    condition. -/
theorem quadraticResponseSchema_holds (lam : ℝ) (M : HTVIB.Model ℝ) :
    quadraticResponseSchema lam M :=
  ⟨fun q => left_groundSurface_quadratic lam q,
    fun e00 q => left_excitedSurface_quadratic lam e00 q,
    fun h Q => right_rate_quadratic M h Q⟩

/-- **Bridge premise B1 is discharged** from the two accepted interfaces. -/
theorem bridgePremise_holds (lam e00 : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : bridgePremise lam e00 M Γ := by
  refine ⟨quadraticResponseSchema_holds lam M, ?_, ?_, ?_⟩
  · exact left_reorganization_quadratic lam e00
  · exact left_stokesShift_quadratic lam e00
  · intro hmu0 hmean
    exact right_meanRate_quadratic M hmu0 Γ hmean

/-- The full formal coincidence follows for every pair of parameters and
    environments; positivity of the left shift and of the right rate
    coefficient is added in the public `Result`. -/
theorem result (lam e00 : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : ResultStatement lam e00 M Γ := by
  refine ⟨bridgePremise_holds lam e00 M Γ, ?_, ?_, ?_, ?_⟩
  · exact left_stokesShift_quadratic lam e00
  · exact StokesShift.stokes_shift_eq_two_lambda lam e00
  · exact left_reorganization_quadratic lam e00
  · intro hmu0 hmean
    exact right_meanRate_eq_variance M hmu0 Γ hmean

end

end ChemRelation
