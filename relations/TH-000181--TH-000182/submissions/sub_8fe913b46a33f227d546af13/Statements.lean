import Definitions
import Proofs

/-!
# Relation statements: Gibbs adsorption isotherm vs Kelvin curvature equation

Main relation declaration `ChemRelation.Result`: a conditional composition of
the right Kelvin curvature theorem with the left Gibbs adsorption logarithmic
derivative framework on the shared single-component pure planar sector.
-/

namespace ChemRelation

/-- Main relation-level theorem (**conditional composition**).

For any `Kelvin.KelvinModel M`, radius `r > 0`, vapor pressure `p > 0` and
droplet equilibrium `Kelvin.DropletEquilibrium M r p`:

1. the right Kelvin equation holds (`Kelvin.kelvin_equation`):
   `log(p/p∞) = kelvinExponent M r`, `p = kelvinPressure M r`, `p∞ < p`;
2. the left Gibbs adsorption framework applies to the induced single-component
   planar interface `gibbsPlanarOfKelvin M p hp` and activity model
   `gibbsActivityOfKelvin M p hp`: zero surface excess, vanishing logarithmic
   activity slope, and the explicit logarithmic derivative furnished by
   `GIBBSADS.activity_log_derivative`;
3. the left logarithmic activity coordinate `Real.log (activity 0)` equals the
   right Kelvin exponent `kelvinExponent M r`.

All physical bridge hypotheses are carried explicitly by the induced structures
and the two bridge premises B1 (`bridge_vaporActivity`) and B2
(`bridge_planarZeroExcess`); no extra axiom is introduced. -/
theorem Result (M : Kelvin.KelvinModel) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (heq : Kelvin.DropletEquilibrium M r p) :
    (Real.log (p / M.pInf) = Kelvin.kelvinExponent M r ∧
      p = Kelvin.kelvinPressure M r ∧ M.pInf < p) ∧
    ((gibbsPlanarOfKelvin M p hp).excess 0 = 0 ∧
      GIBBSADS.activityLogSlope (gibbsPlanarOfKelvin M p hp)
        (gibbsActivityOfKelvin M p hp) 0 = 0 ∧
      HasDerivAt
        (GIBBSADS.logActivitySlice (gibbsPlanarOfKelvin M p hp)
          (gibbsActivityOfKelvin M p hp) 0)
        (-((gibbsPlanarOfKelvin M p hp).R * (gibbsPlanarOfKelvin M p hp).T *
            (gibbsPlanarOfKelvin M p hp).excess 0))
        (Real.log ((gibbsActivityOfKelvin M p hp).activity 0))) ∧
    Real.log ((gibbsActivityOfKelvin M p hp).activity 0) = Kelvin.kelvinExponent M r := by
  have hkelvin := Kelvin.kelvin_equation M hr hp heq
  have hderiv := GIBBSADS.activity_log_derivative (gibbsPlanarOfKelvin M p hp)
    (gibbsActivityOfKelvin M p hp) 0
  have hexcess := gibbsPlanar_excess_zero M p hp 0
  have hslope := activityLogSlope_zero_of_kelvin M p hp
  have halign : Real.log ((gibbsActivityOfKelvin M p hp).activity 0) =
      Kelvin.kelvinExponent M r := by
    rw [activity_log_eq_kelvin_log M p hp]
    exact hkelvin.1
  exact ⟨hkelvin, ⟨hexcess, hslope, hderiv⟩, halign⟩

/-- Non-empty concrete witness on the right witness model
`Kelvin.witnessModel` at `r = 1`, `p = exp 2`: the composed theorem applies,
the Kelvin exponent is `2`, the induced left zero-excess interface has
logarithmic activity slope `0`, and its logarithmic activity coordinate is `2`. -/
theorem witness_composed_kelvin_gibbs :
    (Real.log (Real.exp 2 / Kelvin.witnessModel.pInf) = 2 ∧
      Kelvin.witnessModel.pInf < Real.exp 2 ∧
      (gibbsPlanarOfKelvin Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2)).excess 0 = 0 ∧
      GIBBSADS.activityLogSlope
        (gibbsPlanarOfKelvin Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2))
        (gibbsActivityOfKelvin Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2)) 0 = 0 ∧
      Real.log ((gibbsActivityOfKelvin Kelvin.witnessModel (Real.exp 2) (Real.exp_pos 2)).activity 0)
        = 2) := by
  have h := Result Kelvin.witnessModel (r := 1) (p := Real.exp 2)
    (by norm_num) (Real.exp_pos 2) Kelvin.witness_equilibrium
  have hexp : Kelvin.kelvinExponent Kelvin.witnessModel 1 = 2 := by
    simp [Kelvin.kelvinExponent, Kelvin.witnessModel, Kelvin.witnessConstants]
  refine ⟨?_, ?_, h.2.1.1, h.2.1.2.1, ?_⟩
  · rw [h.1.1, hexp]
  · exact h.1.2.2
  · rw [h.2.2, hexp]

end ChemRelation
