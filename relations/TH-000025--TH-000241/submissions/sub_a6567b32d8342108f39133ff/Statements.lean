import Definitions
import Proofs

/-!
# Einstein detailed balance × Herzberg–Teller dark-state activation: statements

Main relation declaration `ChemRelation.Result` plus the concrete non-vacuity
witnesses on both sides and the concrete numeric instance of the only formal
correspondence available in the declared candidate space (the template
instantiation of the right ensemble identity inside the left detailed-balance
predicate at `g1 = 1`).

The verdict is `not_established` / `mathematicalCoincidence`: the two accepted
interfaces share no physical quantity (dimensionless Einstein degeneracies and
`m³ J⁻¹ s⁻²`-type B coefficients on the left; a nuclear-coordinate-dependent
radiative rate in `s⁻¹` on the right), and the only formal link is the purely
algebraic template instantiation recorded below.  `not_established` is not
"unrelated".
-/

namespace ChemRelation

open MeasureTheory

/-- Left non-vacuity witness: `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 2` satisfies
both the card's absorption-coefficient identity and detailed balance. -/
theorem left_witness :
    Einstein.absorptionCoefficient 2 1 2 = (1 : ℝ) ∧ Einstein.detailedBalance 2 1 1 2 :=
  Einstein.nontriviality_witness

/-- Right non-vacuity witness: on the concrete Condon-dark model `witnessModel`
(`C = 1`, `μ₀ = 0`, `b = 1`) the Dirac environment at `0` has ensemble rate `0`
and the symmetric two-point environment has ensemble rate `1`. -/
theorem right_witness :
    (∫ q, HTVIB.witnessModel.radiativeRate q ∂(HTVIB.diracEnv 0).μ = 0) ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ = 1) :=
  ⟨HTVIB.witness_meanRate_dirac, HTVIB.witness_meanRate_twoPoint⟩

/-- Concrete numeric instance of the template correspondence: on
`witnessModel` and `twoPointEnv` the substitution reads `g1 = 1`,
`g2 = C ‖b‖² = 1`, `B12 = ⟨k_r⟩ = 1`, `B21 = σ² = 1`, so the left predicate is
`1 * 1 = 1 * 1` and the left absorption coefficient equals `1`. -/
theorem template_witness :
    Einstein.detailedBalance 1 (HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2)
        (∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ)
        HTVIB.twoPointEnv.variance ∧
      Einstein.absorptionCoefficient 1 (HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2)
        HTVIB.twoPointEnv.variance = 1 := by
  have h1 : HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2 = 1 := by
    simp [HTVIB.witnessModel]
  have h2 : (∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ) = 1 :=
    HTVIB.witness_meanRate_twoPoint
  have h3 : HTVIB.twoPointEnv.variance = 1 := HTVIB.twoPointEnv_variance
  rw [h1, h2, h3]
  constructor <;> norm_num [Einstein.detailedBalance, Einstein.absorptionCoefficient]

/-- **Main relation declaration (`ChemRelation.Result`).**

Bundles, with both interfaces referenced:
* the discharged template-instantiation bridge `bridgePremise_templateInstance`
  and its absorption-coefficient consequence;
* the refutation of the candidate "shared prefactor" bridge `B2`;
* concrete non-vacuity witnesses on the left and on the right, and a concrete
  numeric instance of the template correspondence;
* boundary evidence that left detailed balance can fail while the right
  ensemble identity holds (no definitional/result equivalence). -/
theorem Result :
    bridgePremise_templateInstance ∧
    ¬ bridgePremise_sharedPrefactor ∧
    (Einstein.absorptionCoefficient 2 1 2 = (1 : ℝ) ∧ Einstein.detailedBalance 2 1 1 2) ∧
    ((∫ q, HTVIB.witnessModel.radiativeRate q ∂(HTVIB.diracEnv 0).μ = 0) ∧
      (∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ = 1)) ∧
    (¬ Einstein.detailedBalance 2 1 1 1) ∧
    (Einstein.absorptionCoefficient 1 1 1 = 1) ∧
    (Einstein.detailedBalance 1 (HTVIB.witnessModel.C * ‖HTVIB.witnessModel.b‖ ^ 2)
        (∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ)
        HTVIB.twoPointEnv.variance) ∧
    (∀ (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment), M.mu0 = 0 → Γ.mean = 0 →
      Einstein.absorptionCoefficient 1 (M.C * ‖M.b‖ ^ 2) Γ.variance =
        ∫ q, M.radiativeRate q ∂Γ.μ) := by
  refine ⟨templateInstance_proved, not_sharedPrefactor, left_witness, right_witness,
    Einstein.nontriviality_counterexample.2, ?_, template_witness.1, ?_⟩
  · norm_num [Einstein.absorptionCoefficient]
  · intro M Γ hmu hmean
    exact template_absorptionCoefficient_eq_meanRate M Γ hmu hmean

end ChemRelation
