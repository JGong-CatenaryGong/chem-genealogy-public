import Statements
import Mathlib.Tactic.NormNum

/-!
# Gibbs adsorption isotherm: concrete witnesses and nontriviality checks

The linear witness family `linearInterface k` has two species, `R = T = P = 1`,
unit area, zero chemical potentials, and surface tension
`γ(μ) = -k μ_solute`.  Its Gibbs differential holds by construction with
`Γ_solvent = 0`, `Γ_solute = k`.  The activity and ideal dilute concentration
models use `a_i = 1`, `K_i = 1`, `C_i = 1`.

The checks below establish that the interface, activity, and dilute-solute
structures are inhabited, that the zero-solvent-excess dividing-surface
convention is consistent, that the main theorem applies, and that both signs
of the logarithmic slope occur with the corresponding signed surface excess.
-/

namespace GIBBSADS

open ChemLean.Kernel
open scoped BigOperators

noncomputable section

/-- Surface amounts `n_i^σ` for the linear witness: zero for the solvent and
`k` for the solute. -/
def linearNSigma (k : ℝ) : Fin 2 → ℝ :=
  fun i => if i = soluteIndex then k else 0

/-- Linear witness surface tension `γ(μ) = -k μ_solute`. -/
def linearGamma (k : ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun μ => -k * μ soluteIndex

/-- The linear witness satisfies the directional Gibbs adsorption differential
with `Γ_solvent = 0` and `Γ_solute = k`. -/
theorem linearInterface_isotherm (k : ℝ) :
    HasGibbsAdsorptionDifferential (linearGamma k)
      (fun i => surfaceExcessDensity (linearNSigma k) 1 i) (fun _ => 0) := by
  intro v
  have hlin : HasDerivAt (fun t : ℝ => t * v soluteIndex) (v soluteIndex) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v soluteIndex)
  have hscaled : HasDerivAt (fun t : ℝ => (-k) * (t * v soluteIndex))
      ((-k) * v soluteIndex) 0 :=
    hlin.const_mul (-k)
  have hsum : (∑ i : Fin 2, surfaceExcessDensity (linearNSigma k) 1 i * v i) =
      k * v soluteIndex := by
    rw [Fin.sum_univ_two]
    simp [surfaceExcessDensity, linearNSigma, soluteIndex]
  have hcoef : (-k) * v soluteIndex = -(k * v soluteIndex) := by ring
  rw [hsum, ← hcoef]
  simpa [linearGamma] using hscaled

/-- The concrete planar interface witness with `R = T = P = area = 1` and
fixed dividing surface `0`. -/
def linearInterface (k : ℝ) : PlanarInterface (Fin 2) where
  R := 1
  R_pos := by norm_num
  T := 1
  T_pos := by norm_num
  P := 1
  P_pos := by norm_num
  area := 1
  area_pos := by norm_num
  dividingSurface := 0
  nSigma := linearNSigma k
  gamma := linearGamma k
  mu := fun _ => 0
  isotherm := linearInterface_isotherm k

/-- Unit activity witness `a_i = 1`, `μ_i° = 0` for `linearInterface`. -/
def unitActivityModel (k : ℝ) : ActivityModel (linearInterface k) where
  muStd := fun _ => 0
  activity := fun _ => 1
  activity_pos := by intro i; norm_num
  mu_eq := by
    intro i
    simp [linearInterface, Real.log_one]

/-- Unit ideal dilute concentration witness `K_i = C_i = 1` for the linear
interface. -/
def unitConcentrationModel (k : ℝ) :
    DiluteConcentrationModel (linearInterface k) (unitActivityModel k) where
  K := fun _ => 1
  K_pos := by intro i; norm_num
  C := fun _ => 1
  C_pos := by intro i; norm_num
  activity_eq := by
    intro i
    simp [unitActivityModel]

/-- The linear witness satisfies the binary zero-solvent-excess convention. -/
theorem linearWitness_zero_solvent_excess (k : ℝ) :
    ZeroSolventExcess (linearInterface k) := by
  simp [ZeroSolventExcess, solventIndex, soluteIndex, linearInterface,
    PlanarInterface.excess, surfaceExcessDensity, linearNSigma]

/-- The activity logarithmic slope of the linear witness is `-k`. -/
theorem linearWitness_activity_slope (k : ℝ) :
    activityLogSlope (linearInterface k) (unitActivityModel k) soluteIndex = -k := by
  have h := (activity_log_derivative (linearInterface k) (unitActivityModel k)
    soluteIndex).deriv
  calc
    activityLogSlope (linearInterface k) (unitActivityModel k) soluteIndex =
        -((linearInterface k).R * (linearInterface k).T *
          (linearInterface k).excess soluteIndex) := h
    _ = -k := by
      simp [linearInterface, PlanarInterface.excess, surfaceExcessDensity,
        linearNSigma, soluteIndex]

/-- The concentration logarithmic slope of the linear witness is `-k`. -/
theorem linearWitness_concentration_slope (k : ℝ) :
    concentrationLogSlope (linearInterface k) (unitActivityModel k)
      (unitConcentrationModel k) soluteIndex = -k := by
  have h := (concentration_log_derivative (linearInterface k) (unitActivityModel k)
    (unitConcentrationModel k) soluteIndex).deriv
  calc
    concentrationLogSlope (linearInterface k) (unitActivityModel k)
        (unitConcentrationModel k) soluteIndex =
        -((linearInterface k).R * (linearInterface k).T *
          (linearInterface k).excess soluteIndex) := h
    _ = -k := by
      simp [linearInterface, PlanarInterface.excess, surfaceExcessDensity,
        linearNSigma, soluteIndex]

/-- Non-vacuity: the interface model, activity model, and dilute concentration
model are all inhabited. -/
theorem witness_nonempty :
    Nonempty (PlanarInterface (Fin 2)) ∧
    Nonempty (Σ I : PlanarInterface (Fin 2), ActivityModel I) ∧
    Nonempty (Σ I : PlanarInterface (Fin 2), Σ A : ActivityModel I,
      DiluteConcentrationModel I A) := by
  refine ⟨⟨linearInterface 2⟩, ⟨⟨linearInterface 2, unitActivityModel 2⟩⟩, ?_⟩
  exact ⟨⟨linearInterface 2, unitActivityModel 2, unitConcentrationModel 2⟩⟩

/-- The main theorem applies to the concrete witness and recovers the positive
surface excess `Γ_solute = 2` from the negative slope `-2`. -/
theorem witness_positive_excess :
    (linearInterface 2).excess soluteIndex = 2 ∧
    activityLogSlope (linearInterface 2) (unitActivityModel 2) soluteIndex = -2 ∧
    activityLogSlope (linearInterface 2) (unitActivityModel 2) soluteIndex < 0 ∧
    0 < (linearInterface 2).excess soluteIndex := by
  have hmain := gibbs_adsorption_derivative (linearInterface 2) (unitActivityModel 2)
    (unitConcentrationModel 2) soluteIndex
  have hslope : activityLogSlope (linearInterface 2) (unitActivityModel 2)
      soluteIndex = -2 := linearWitness_activity_slope 2
  have hexcess : (linearInterface 2).excess soluteIndex = 2 := by
    simp [linearInterface, PlanarInterface.excess, surfaceExcessDensity,
      linearNSigma, soluteIndex]
  refine ⟨hexcess, hslope, ?_, ?_⟩
  · rw [hslope]; norm_num
  · rw [hexcess]; norm_num

/-- A second witness with `k = -2` has positive slope `2` and negative surface
excess `-2`, realizing the opposite sign branch of the same convention. -/
theorem witness_negative_excess :
    (linearInterface (-2)).excess soluteIndex = -2 ∧
    activityLogSlope (linearInterface (-2)) (unitActivityModel (-2)) soluteIndex = 2 ∧
    0 < activityLogSlope (linearInterface (-2)) (unitActivityModel (-2)) soluteIndex ∧
    (linearInterface (-2)).excess soluteIndex < 0 := by
  have hmain := gibbs_adsorption_derivative (linearInterface (-2))
    (unitActivityModel (-2)) (unitConcentrationModel (-2)) soluteIndex
  have hslope : activityLogSlope (linearInterface (-2)) (unitActivityModel (-2))
      soluteIndex = 2 := by
    have h := linearWitness_activity_slope (-2)
    norm_num at h ⊢
    exact h
  have hexcess : (linearInterface (-2)).excess soluteIndex = -2 := by
    simp [linearInterface, PlanarInterface.excess, surfaceExcessDensity,
      linearNSigma, soluteIndex]
  refine ⟨hexcess, hslope, ?_, ?_⟩
  · rw [hslope]; norm_num
  · rw [hexcess]; norm_num

end

end GIBBSADS
