import Proofs.Basic

noncomputable section

namespace CONVEXPHASE

/-- The strict-interior lever rule: both phase fractions are positive, their
    formulas are the two lever arms, and composition balance is exact. -/
theorem lever_rule {xα x xβ : ℝ} (hxα : xα < x) (hxβ : x < xβ) :
    0 < betaFraction xα x xβ ∧
    betaFraction xα x xβ < 1 ∧
    1 - betaFraction xα x xβ = (xβ - x) / (xβ - xα) ∧
    alphaFraction xα x xβ = (xβ - x) / (xβ - xα) ∧
    x = mixtureComposition xα xβ (betaFraction xα x xβ) := by
  have horder : xα < xβ := lt_trans hxα hxβ
  have hx : x ∈ Set.Icc xα xβ := ⟨hxα.le, hxβ.le⟩
  exact ⟨betaFraction_pos hxα hxβ, betaFraction_lt_one hxα hxβ,
    lever_alphaFraction horder, alphaFraction_eq horder,
    lever_composition horder hx⟩

/-- On the whole contact interval, a supporting common tangent both realizes
    the equilibrium energy and makes that restriction convex. -/
theorem equilibrium_common_tangent {ι : Type*} {phases : ι → PhaseCurve}
    {E : ℝ → ℝ} (hE : IsLowerConvexEnvelope phases E)
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b)
    (horder : xα < xβ) {x : ℝ} (hx : x ∈ Set.Icc xα xβ) :
    E x = tangentLine m b x ∧ ConvexOn ℝ (Set.Icc xα xβ) E := by
  exact ⟨equilibrium_eq_tangentLine_on hE T horder hx,
    equilibrium_convexOn_coexistence hE T horder⟩

/-- **Primary theorem for TH-000208.** In a fixed-temperature, fixed-pressure
    bulk-phase model with negligible interfacial energy, a global supporting
    common tangent gives equal contact derivatives and secant slope, equal A
    and B chemical potentials, and the strict-interior lever-rule fractions.
    The corresponding mixture conserves composition and realizes the lower
    convex-envelope equilibrium energy on the common tangent. -/
theorem convexphase_main {ι : Type*} (M : BulkPhaseModel ι)
    (α β : ι) {xα xβ m b x : ℝ}
    (T : CommonTangent M.phases α β xα xβ m b)
    (hxα : xα < x) (hxβ : x < xβ) :
    deriv (M.phases α).g xα = deriv (M.phases β).g xβ ∧
    deriv (M.phases β).g xβ =
      ((M.phases β).g xβ - (M.phases α).g xα) / (xβ - xα) ∧
    chemicalPotentialA (M.phases α) xα = chemicalPotentialA (M.phases β) xβ ∧
    chemicalPotentialB (M.phases α) xα = chemicalPotentialB (M.phases β) xβ ∧
    0 < betaFraction xα x xβ ∧
    betaFraction xα x xβ < 1 ∧
    1 - betaFraction xα x xβ = (xβ - x) / (xβ - xα) ∧
    x = mixtureComposition xα xβ (betaFraction xα x xβ) ∧
    M.equilibriumEnergy x = tangentLine m b x ∧
    M.equilibriumEnergy x =
      mixtureEnergy (M.phases α).g (M.phases β).g xα xβ
        (betaFraction xα x xβ) := by
  have horder : xα < xβ := lt_trans hxα hxβ
  have hne : xα ≠ xβ := ne_of_lt horder
  have hx : x ∈ Set.Icc xα xβ := ⟨hxα.le, hxβ.le⟩
  have hslopes := common_tangent_slopes T hne
  have hmu := common_tangent_chemical_potentials T
  have hcomp := lever_composition horder hx
  have hE := equilibrium_eq_tangentLine_on M.envelope T horder hx
  have hmix := mixtureEnergy_eq_tangentLine T hcomp
  refine ⟨hslopes.1, hslopes.2, hmu.1, hmu.2,
    betaFraction_pos hxα hxβ, betaFraction_lt_one hxα hxβ,
    lever_alphaFraction horder, hcomp, hE, ?_⟩
  exact hE.trans hmix.symm

end CONVEXPHASE
