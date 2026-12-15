import Definitions

/-!
# Relation proofs: Gibbs adsorption isotherm vs Kelvin curvature equation

Auxiliary lemmas establishing the bridge premises and the joint composition.
-/

namespace ChemRelation

/-- Bridge B1 holds by definition of `Kelvin.chemicalPotentialVapor`. -/
theorem bridge_vaporActivity (M : Kelvin.KelvinModel) (p : ℝ) :
    bridgePremise_vaporActivity M p := by
  unfold bridgePremise_vaporActivity Kelvin.chemicalPotentialVapor
  rfl

/-- Bridge B2: the induced planar interface has zero surface excess and
constant surface tension `M.gamma`. -/
theorem bridge_planarZeroExcess (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) :
    bridgePremise_planarZeroExcess M p hp := by
  refine ⟨?_, ?_, ?_⟩
  · simp [gibbsPlanarOfKelvin, GIBBSADS.PlanarInterface.excess,
      GIBBSADS.surfaceExcessDensity]
  · intro μ
    rfl
  · intro i
    rfl

/-- The induced planar interface has zero surface excess in every component. -/
theorem gibbsPlanar_excess_zero (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p)
    (i : Fin 1) : (gibbsPlanarOfKelvin M p hp).excess i = 0 := by
  simp [gibbsPlanarOfKelvin, GIBBSADS.PlanarInterface.excess,
    GIBBSADS.surfaceExcessDensity]

/-- For the induced zero-excess planar interface, the logarithmic activity
slope of surface tension vanishes. -/
theorem activityLogSlope_zero_of_kelvin (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) :
    GIBBSADS.activityLogSlope (gibbsPlanarOfKelvin M p hp)
      (gibbsActivityOfKelvin M p hp) 0 = 0 := by
  have h := GIBBSADS.surface_excess_from_activity_slope (gibbsPlanarOfKelvin M p hp)
    (gibbsActivityOfKelvin M p hp) 0
  have hzero : (gibbsPlanarOfKelvin M p hp).excess 0 = 0 :=
    gibbsPlanar_excess_zero M p hp 0
  rw [hzero] at h
  have hRT : (gibbsPlanarOfKelvin M p hp).R * (gibbsPlanarOfKelvin M p hp).T ≠ 0 :=
    ne_of_gt (GIBBSADS.RT_pos (gibbsPlanarOfKelvin M p hp))
  have hneg : -(GIBBSADS.activityLogSlope (gibbsPlanarOfKelvin M p hp)
      (gibbsActivityOfKelvin M p hp) 0) /
      ((gibbsPlanarOfKelvin M p hp).R * (gibbsPlanarOfKelvin M p hp).T) = 0 := h.symm
  rw [div_eq_zero_iff] at hneg
  rcases hneg with hneg | hbad
  · linarith
  · exact absurd hbad hRT

/-- The left logarithmic activity coordinate of the induced model is the
Kelvin vapor-pressure logarithm. -/
theorem activity_log_eq_kelvin_log (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) :
    Real.log ((gibbsActivityOfKelvin M p hp).activity 0) = Real.log (p / M.pInf) := by
  rfl

/-- Boundary/exclusion lemma: the bridge only embeds the pure single-component
zero-excess planar sector; it does not cover the left binary solute model with
nonzero solute surface excess (`linearInterface 2` has solute excess `2`). -/
theorem exclusion_binary_solute_outside_bridge :
    (gibbsPlanarOfKelvin Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2)).excess 0 = 0 ∧
    (GIBBSADS.linearInterface 2).excess GIBBSADS.soluteIndex = 2 := by
  refine ⟨gibbsPlanar_excess_zero Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2) 0, ?_⟩
  simp [GIBBSADS.linearInterface, GIBBSADS.PlanarInterface.excess,
    GIBBSADS.surfaceExcessDensity, GIBBSADS.linearNSigma, GIBBSADS.soluteIndex]

/-- Compatibility boundary: the Kelvin planar reference state (`κ = 0`) is
precisely the planar coexistence state of the two phases. -/
theorem boundary_planar_reference (M : Kelvin.KelvinModel) :
    Kelvin.kelvinPressureKappa M 0 = M.pInf ∧
    Kelvin.chemicalPotentialVapor M M.pInf = Kelvin.chemicalPotentialLiquid M M.pInf :=
  ⟨Kelvin.kelvin_kappa_zero M, Kelvin.planar_coexistence M⟩

end ChemRelation
