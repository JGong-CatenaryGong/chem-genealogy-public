import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Relation definitions: Gibbs adsorption isotherm vs Kelvin curvature equation

Bridge premises and explicit model maps between `TH-000181` (Gibbs adsorption
isotherm and surface-excess derivative) and `TH-000182` (Kelvin curvature
equation for equilibrium vapor pressure).

The composition uses only the single-component pure planar sector:
* the Kelvin ideal-vapor chemical potential
  `Kelvin.chemicalPotentialVapor M p = M.mu0 + R T log (p / p∞)` is an instance
  of the left `GIBBSADS.ActivityModel` logarithmic law with activity
  `a = p / p∞` and standard offset `μ° = M.mu0`;
* the planar reference surface tension `M.gamma` (constant scalar in
  `Kelvin.KelvinModel`) is represented on the left as the constant function
  `fun _ => M.gamma` with zero surface excess (`Γ = 0`, zero-excess dividing
  surface convention), so the left Gibbs differential holds trivially.
-/

namespace ChemRelation

/-- Plain symbol-mapping record for the relation report. -/
structure SymbolMap where
  leftSymbol : String
  rightSymbol : String
  mapping : String

/-- The three symbol correspondences used in the composition. -/
def kelvinGibbsSymbolMap : SymbolMap :=
  { leftSymbol := "GIBBSADS.ActivityModel.muStd / activity (μ = μ° + RT ln a)"
    rightSymbol := "Kelvin.mu0 / p∞ (μ_v(p) = μ0 + RT ln(p/p∞))"
    mapping := "single-species substitution a = p/p∞, μ° = mu0" }

/-- The planar interface induced from a Kelvin model at an arbitrary positive
vapor pressure `p`: one species (`Fin 1`), fixed zero-excess dividing surface,
constant planar surface tension equal to `M.gamma`, and equilibrium chemical
potential equal to the ideal-vapor chemical potential. -/
noncomputable def gibbsPlanarOfKelvin (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) :
    GIBBSADS.PlanarInterface (Fin 1) where
  R := M.constants.R
  R_pos := M.constants.R_pos
  T := M.T
  T_pos := M.T_pos
  P := M.pInf
  P_pos := M.pInf_pos
  area := 1
  area_pos := by norm_num
  dividingSurface := 0
  nSigma := fun _ => 0
  gamma := fun _ => M.gamma
  mu := fun _ => Kelvin.chemicalPotentialVapor M p
  isotherm := by
    intro v
    have hsum : (∑ i : Fin 1,
        GIBBSADS.surfaceExcessDensity (fun _ : Fin 1 => (0 : ℝ)) 1 i * v i) = 0 := by
      simp [GIBBSADS.surfaceExcessDensity]
    rw [hsum, neg_zero]
    simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := M.gamma))

/-- The activity model induced from the Kelvin ideal vapor at pressure `p`:
`a = p / p∞`, `μ° = M.mu0`. -/
noncomputable def gibbsActivityOfKelvin (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) :
    GIBBSADS.ActivityModel (gibbsPlanarOfKelvin M p hp) where
  muStd := fun _ => M.mu0
  activity := fun _ => p / M.pInf
  activity_pos := fun _ => div_pos hp M.pInf_pos
  mu_eq := by
    intro i
    rfl

/-- Bridge premise B1 (definitional alignment of the logarithmic chemical
potential law): the Kelvin ideal-vapor chemical potential has the left
activity-model form with `a = p / p∞` and `μ° = M.mu0`. -/
def bridgePremise_vaporActivity (M : Kelvin.KelvinModel) (p : ℝ) : Prop :=
  Kelvin.chemicalPotentialVapor M p =
    M.mu0 + M.constants.R * M.T * Real.log (p / M.pInf)

/-- Bridge premise B2 (planar zero-excess embedding): the Kelvin model's
constant planar surface tension is represented by the left surface-tension
function `fun _ => M.gamma` on the single-species planar interface, with zero
surface excess and the vapor chemical potential at `p`. -/
def bridgePremise_planarZeroExcess (M : Kelvin.KelvinModel) (p : ℝ) (hp : 0 < p) : Prop :=
  (gibbsPlanarOfKelvin M p hp).excess 0 = 0 ∧
    (∀ μ : Fin 1 → ℝ, (gibbsPlanarOfKelvin M p hp).gamma μ = M.gamma) ∧
    (∀ i : Fin 1, (gibbsPlanarOfKelvin M p hp).mu i = Kelvin.chemicalPotentialVapor M p)

end ChemRelation
