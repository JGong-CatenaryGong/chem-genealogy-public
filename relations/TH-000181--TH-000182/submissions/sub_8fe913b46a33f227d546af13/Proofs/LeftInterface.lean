/-
Source: theory_no TH-000181, version 1, submission_id sub_be2c32c9cc22f29f81f34cf0.
Faithful interface copy: all declarations, namespaces and signatures from the
accepted left formalization (Definitions.lean, Statements.lean,
Proofs/Witness.lean) are preserved unchanged.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-!
# Gibbs adsorption isotherm and surface-excess derivative: definitions

This file formalizes the planar equilibrium Gibbs dividing-surface model used by
`TH-000181`.  The thermodynamic potentials are real-valued functions of the
chemical-potential vector at fixed temperature and pressure.  The Gibbs
adsorption equation is encoded at a fixed equilibrium state as the directional
differential

`-dγ = ∑ i, Γ_i dμ_i`,

i.e. along every direction `v` the one-dimensional derivative of
`γ(μ + t • v)` at `t = 0` equals `-∑ i, Γ_i * v_i`.  The activity and ideal
dilute concentration laws are introduced as explicit model structures so that
the logarithmic-slope identities have no hidden hypotheses.
-/

namespace GIBBSADS

open ChemLean.Kernel
open scoped BigOperators

noncomputable section

/-! ## Dimensions, quantities, and unit conventions -/

/-- Surface tension has the dimension of energy per area (`J m^-2`). -/
def surfaceTensionDim : Dimension := Dimension.energy - Dimension.area

/-- Surface-excess amount per area has the dimension of amount per area (`mol m^-2`). -/
def surfaceExcessDim : Dimension := Dimension.amount - Dimension.area

/-- Molar gas constant has the dimension of molar energy per temperature (`J mol^-1 K^-1`). -/
def molarGasConstantDim : Dimension := Dimension.molarEnergy - Dimension.temperature

/-- Surface tension as a dimension-tagged quantity. -/
abbrev SurfaceTension := Quantity surfaceTensionDim

/-- Surface-excess amount per area as a dimension-tagged quantity. -/
abbrev SurfaceExcessAmount := Quantity surfaceExcessDim

/-- Chemical potential as a dimension-tagged quantity. -/
abbrev ChemicalPotential := Quantity Dimension.molarEnergy

/-- Bulk concentration as a dimension-tagged quantity. -/
abbrev Concentration := Quantity Dimension.concentration

/-- Dimensionless thermodynamic activity as a dimension-tagged quantity. -/
abbrev Activity := Quantity Dimension.dimensionless

/-- Molar gas constant as a dimension-tagged quantity. -/
abbrev MolarGasConstant := Quantity molarGasConstantDim

/-- Unit and reference-state convention for surface tension `γ`. -/
def surfaceTensionConvention : QuantityConvention :=
  { symbol := "γ"
    unit := "J m^-2"
    reference := "planar two-phase interface at fixed T, p and fixed dividing surface" }

/-- Unit and reference-state convention for surface excess `Γ_i`. -/
def surfaceExcessConvention : QuantityConvention :=
  { symbol := "Γ_i"
    unit := "mol m^-2"
    reference := "surface excess n_i^σ / A with a fixed dividing surface" }

/-- Unit and reference-state convention for chemical potential `μ_i`. -/
def chemicalPotentialConvention : QuantityConvention :=
  { symbol := "μ_i"
    unit := "J mol^-1"
    reference := "equilibrium bulk chemical potential at fixed T" }

/-- Unit and reference-state convention for bulk concentration `C_i`. -/
def concentrationConvention : QuantityConvention :=
  { symbol := "C_i"
    unit := "mol m^-3"
    reference := "bulk concentration of an ideal dilute solute" }

/-- Unit and reference-state convention for dimensionless activity `a_i`. -/
def activityConvention : QuantityConvention :=
  { symbol := "a_i"
    unit := "1"
    reference := "dimensionless activity, a_i = exp ((μ_i - μ_i°) / (R T))" }

/-- Unit and reference-state convention for the molar gas constant `R`. -/
def molarGasConstantConvention : QuantityConvention :=
  { symbol := "R"
    unit := "J mol^-1 K^-1"
    reference := "positive molar gas constant" }

/-! ## Basic Gibbs dividing-surface definitions -/

/-- The surface-excess amount per area, `Γ_i = n_i^σ / A`.

The dividing surface is part of the data through the surface amounts `n_i^σ`;
changing the dividing surface changes `n_i^σ` while the interface area `A` is
fixed. -/
def surfaceExcessDensity {ι : Type*} (nSigma : ι → ℝ) (A : ℝ) (i : ι) : ℝ :=
  nSigma i / A

/-- The Gibbs adsorption differential at a fixed equilibrium state.

For every tangent direction `v` in chemical-potential space, the one-dimensional
derivative of `γ(μ + t • v)` at `t = 0` is `-∑ i, Γ_i * v_i`.  This is the
coordinate-free form of `-dγ = ∑ i, Γ_i dμ_i` at the declared state `μ`. -/
def HasGibbsAdsorptionDifferential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : (ι → ℝ) → ℝ) (Γ : ι → ℝ) (μ : ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, HasDerivAt (fun t : ℝ => γ (μ + t • v)) (-∑ i, Γ i * v i) 0

/-- A planar equilibrium two-phase interface with a fixed dividing surface.

The fields `R`, `T`, `P`, and `area` are positive real values in coherent SI
units.  `dividingSurface` records the fixed dividing-surface choice; `nSigma`
are the surface-excess amounts relative to that choice and `excess` is
`n_i^σ / A`.  `gamma` is surface tension as a function of the chemical
potentials at fixed `T`, `p`, and dividing surface.  The field `isotherm` is the
explicit Gibbs adsorption differential at the equilibrium state `mu`. -/
structure PlanarInterface (ι : Type*) [Fintype ι] [DecidableEq ι] where
  R : ℝ
  R_pos : 0 < R
  T : ℝ
  T_pos : 0 < T
  P : ℝ
  P_pos : 0 < P
  area : ℝ
  area_pos : 0 < area
  dividingSurface : ℝ
  nSigma : ι → ℝ
  gamma : (ι → ℝ) → ℝ
  mu : ι → ℝ
  isotherm : HasGibbsAdsorptionDifferential gamma
    (fun i => surfaceExcessDensity nSigma area i) mu

namespace PlanarInterface

/-- The surface-excess density vector `Γ_i = n_i^σ / A` of an interface. -/
abbrev excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) : ι → ℝ :=
  fun i => surfaceExcessDensity I.nSigma I.area i

end PlanarInterface

/-- Activity parametrization of the chemical potentials at fixed `T`:
`μ_i = μ_i° + R T ln a_i`, with dimensionless `a_i > 0`. -/
structure ActivityModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) where
  muStd : ι → ℝ
  activity : ι → ℝ
  activity_pos : ∀ i, 0 < activity i
  mu_eq : ∀ i, I.mu i = muStd i + I.R * I.T * Real.log (activity i)

/-- Ideal dilute solute relation `a_i = K_i C_i`, with positive proportionality
constant `K_i > 0` and positive bulk concentration `C_i > 0`. -/
structure DiluteConcentrationModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) where
  K : ι → ℝ
  K_pos : ∀ i, 0 < K i
  C : ι → ℝ
  C_pos : ∀ i, 0 < C i
  activity_eq : ∀ i, A.activity i = K i * C i

/-- The slice of `γ` along species `i`'s logarithmic activity variable
`u = ln a_i`, with all other chemical potentials `μ_{j ≠ i}` held fixed at the
declared equilibrium state. -/
def logActivitySlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) (u : ℝ) : ℝ :=
  I.gamma (Function.update I.mu i (A.muStd i + I.R * I.T * u))

/-- Shifted standard chemical potential after substituting `ln a_i = ln K_i + ln C_i`. -/
def shiftedMuStd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) : ℝ :=
  A.muStd i + I.R * I.T * Real.log (D.K i)

/-- The slice of `γ` along species `i`'s logarithmic concentration variable
`u = ln C_i`, with pressure and all other concentrations `C_{j ≠ i}` held fixed. -/
def logConcentrationSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) (u : ℝ) : ℝ :=
  I.gamma (Function.update I.mu i (shiftedMuStd I A D i + I.R * I.T * u))

/-- The measurable logarithmic activity slope
`(∂γ / ∂ ln a_i)_{T, μ_{j≠i}}` at the declared equilibrium state. -/
def activityLogSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) : ℝ :=
  deriv (logActivitySlice I A i) (Real.log (A.activity i))

/-- The measurable logarithmic concentration slope
`(∂γ / ∂ ln C_i)_{T,p,C_{j≠i}}` at the declared equilibrium state. -/
def concentrationLogSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) : ℝ :=
  deriv (logConcentrationSlice I A D i) (Real.log (D.C i))

/-! ## Binary dividing-surface convention -/

/-- In a binary solution, index `0` is the solvent. -/
def solventIndex : Fin 2 := 0

/-- In a binary solution, index `1` is the solute. -/
def soluteIndex : Fin 2 := 1

/-- Relative-excess convention for a binary solution: the dividing surface is
chosen so that the solvent surface excess vanishes. -/
def ZeroSolventExcess (I : PlanarInterface (Fin 2)) : Prop :=
  I.excess solventIndex = 0

end

end GIBBSADS


/-!
# Gibbs adsorption isotherm and surface-excess derivative: statements and proofs

The main theorem `GIBBSADS.gibbs_adsorption_derivative` states, for any planar
equilibrium Gibbs interface with an activity parametrization and an ideal dilute
solute concentration relation:

* the logarithmic activity derivative identity
  `Γ_i = -(R T)^{-1} (∂γ / ∂ ln a_i)`;
* the corresponding logarithmic concentration identity
  `Γ_i = -(R T)^{-1} (∂γ / ∂ ln C_i)`;
* the sign correspondence between the logarithmic slope and the signed surface
  excess.

The binary-solution zero-solvent-excess reduction shows explicitly how a fixed
dividing-surface convention removes the solvent term from the Gibbs sum.
-/

namespace GIBBSADS

open ChemLean.Kernel
open scoped BigOperators

noncomputable section

/-! ## Auxiliary calculus and sign lemmas -/

/-- The coordinate partial derivative of `γ` with respect to `μ_i` equals
`-Γ_i`, obtained from the directional Gibbs differential at the equilibrium
state. -/
theorem partial_deriv_eq_neg_excess
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : (ι → ℝ) → ℝ) (Γ : ι → ℝ) (μ : ι → ℝ) (i : ι)
    (h : HasGibbsAdsorptionDifferential γ Γ μ) :
    HasDerivAt (fun x : ℝ => γ (Function.update μ i x)) (-Γ i) (μ i) := by
  let v : ι → ℝ := Pi.single i 1
  have hv := h v
  have hsum : (∑ j : ι, Γ j * v j) = Γ i := by
    simp [v, Pi.single_apply]
  have hg0 : HasDerivAt (fun t : ℝ => γ (μ + t • v)) (-Γ i) 0 := by
    simpa [hsum] using hv
  have hfun : (fun t : ℝ => γ (μ + t • v)) =
      fun t : ℝ => γ (Function.update μ i (μ i + t)) := by
    funext t
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [v, Function.update]
    · simp [v, Function.update, hj]
  have hg : HasDerivAt (fun t : ℝ => γ (Function.update μ i (μ i + t))) (-Γ i) 0 := by
    rwa [hfun] at hg0
  have hinner : HasDerivAt (fun x : ℝ => x - μ i) 1 (μ i) := by
    simpa using (hasDerivAt_id (μ i)).sub_const (μ i)
  have hg' : HasDerivAt (fun t : ℝ => γ (Function.update μ i (μ i + t)))
      (-Γ i) (μ i - μ i) := by
    simpa using hg
  have hcomp := HasDerivAt.comp (x := μ i) (h := fun x : ℝ => x - μ i) hg' hinner
  have hcoef : (-Γ i) * 1 = -Γ i := by ring
  rw [hcoef] at hcomp
  have hcomp' : HasDerivAt
      (fun x : ℝ => γ (Function.update μ i (μ i + (x - μ i)))) (-Γ i) (μ i) := hcomp
  have hfun2 : (fun x : ℝ => γ (Function.update μ i (μ i + (x - μ i)))) =
      fun x : ℝ => γ (Function.update μ i x) := by
    funext x
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update]
    · simp [Function.update, hj]
  rwa [hfun2] at hcomp'

/-- Positivity of `R T` follows from the explicit positive gas constant and
positive absolute temperature carried by the interface model. -/
theorem RT_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) : 0 < I.R * I.T :=
  mul_pos I.R_pos I.T_pos

/-- A logarithmic slope `s = -R T Γ` determines the signed surface excess
`Γ = -s / (R T)` when `R T > 0`. -/
theorem surface_excess_from_slope {s Γ rt : ℝ} (hrt : 0 < rt)
    (hs : s = -(rt * Γ)) :
    Γ = -s / rt := by
  rw [hs]
  field_simp [ne_of_gt hrt]

/-- Sign dictionary between a logarithmic slope `s = -R T Γ` and the signed
surface excess `Γ` when `R T > 0`. -/
theorem sign_of_log_slope {s Γ rt : ℝ} (hrt : 0 < rt)
    (hs : s = -(rt * Γ)) :
    (s < 0 ↔ 0 < Γ) ∧ (0 < s ↔ Γ < 0) ∧ (s = 0 ↔ Γ = 0) := by
  have hrt_ne : rt ≠ 0 := ne_of_gt hrt
  constructor
  · rw [hs, neg_lt_zero]
    exact mul_pos_iff_of_pos_left hrt
  constructor
  · rw [hs]
    have hEq : -(rt * Γ) = rt * (-Γ) := by ring
    rw [hEq, mul_pos_iff_of_pos_left hrt, neg_pos]
  · rw [hs, neg_eq_zero, mul_eq_zero]
    simp [hrt_ne]

/-! ## Logarithmic activity derivative -/

/-- The logarithmic activity derivative identity:
`(∂γ / ∂ ln a_i)_{T, μ_{j≠i}} = -R T Γ_i`. -/
theorem activity_log_derivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) :
    HasDerivAt (logActivitySlice I A i)
      (-(I.R * I.T * I.excess i)) (Real.log (A.activity i)) := by
  have hiso : HasGibbsAdsorptionDifferential I.gamma I.excess I.mu := I.isotherm
  have hpartial := partial_deriv_eq_neg_excess I.gamma I.excess I.mu i hiso
  rw [A.mu_eq i] at hpartial
  have hinner : HasDerivAt (fun u : ℝ => A.muStd i + I.R * I.T * u)
      (I.R * I.T) (Real.log (A.activity i)) := by
    simpa using
      (hasDerivAt_const_mul (x := Real.log (A.activity i)) (I.R * I.T)).const_add (A.muStd i)
  have hcomp := hpartial.comp (Real.log (A.activity i)) hinner
  have hcoef : (-I.excess i) * (I.R * I.T) = -(I.R * I.T * I.excess i) := by ring
  rw [← hcoef]
  change HasDerivAt (fun u : ℝ => I.gamma (Function.update I.mu i (A.muStd i + I.R * I.T * u)))
    ((-I.excess i) * (I.R * I.T)) (Real.log (A.activity i))
  exact hcomp

/-- The Gibbs activity formula: `Γ_i = - (R T)^{-1} ∂γ / ∂ ln a_i`. -/
theorem surface_excess_from_activity_slope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) :
    I.excess i = - activityLogSlope I A i / (I.R * I.T) := by
  have hderiv : activityLogSlope I A i = -(I.R * I.T * I.excess i) := by
    unfold activityLogSlope
    exact (activity_log_derivative I A i).deriv
  exact surface_excess_from_slope (RT_pos I) hderiv

/-- Sign of the activity logarithmic slope versus the signed surface excess. -/
theorem sign_of_activity_slope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I) (i : ι) :
    (activityLogSlope I A i < 0 ↔ 0 < I.excess i) ∧
    (0 < activityLogSlope I A i ↔ I.excess i < 0) ∧
    (activityLogSlope I A i = 0 ↔ I.excess i = 0) := by
  have hderiv : activityLogSlope I A i = -(I.R * I.T * I.excess i) := by
    unfold activityLogSlope
    exact (activity_log_derivative I A i).deriv
  exact sign_of_log_slope (RT_pos I) hderiv

/-! ## Logarithmic concentration derivative for an ideal dilute solute -/

/-- Consistency of the concentration slice: because `a_i = K_i C_i` with
`K_i > 0`, replacing `ln a_i` by `ln K_i + ln C_i` shifts the standard chemical
potential by `R T ln K_i`. -/
theorem concentration_mu_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) :
    I.mu i = shiftedMuStd I A D i + I.R * I.T * Real.log (D.C i) := by
  have hlog : Real.log (A.activity i) =
      Real.log (D.K i) + Real.log (D.C i) := by
    rw [D.activity_eq i, Real.log_mul (ne_of_gt (D.K_pos i)) (ne_of_gt (D.C_pos i))]
  calc
    I.mu i = A.muStd i + I.R * I.T * Real.log (A.activity i) := A.mu_eq i
    _ = A.muStd i + I.R * I.T * (Real.log (D.K i) + Real.log (D.C i)) := by rw [hlog]
    _ = (A.muStd i + I.R * I.T * Real.log (D.K i)) + I.R * I.T * Real.log (D.C i) := by ring
    _ = shiftedMuStd I A D i + I.R * I.T * Real.log (D.C i) := by rw [shiftedMuStd]

/-- The logarithmic concentration derivative identity for an ideal dilute
solute: `(∂γ / ∂ ln C_i)_{T,p,C_{j≠i}} = -R T Γ_i`. -/
theorem concentration_log_derivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) :
    HasDerivAt (logConcentrationSlice I A D i)
      (-(I.R * I.T * I.excess i)) (Real.log (D.C i)) := by
  have hiso : HasGibbsAdsorptionDifferential I.gamma I.excess I.mu := I.isotherm
  have hpartial := partial_deriv_eq_neg_excess I.gamma I.excess I.mu i hiso
  rw [concentration_mu_eq I A D i] at hpartial
  have hinner : HasDerivAt (fun u : ℝ => shiftedMuStd I A D i + I.R * I.T * u)
      (I.R * I.T) (Real.log (D.C i)) := by
    simpa using
      (hasDerivAt_const_mul (x := Real.log (D.C i)) (I.R * I.T)).const_add
        (shiftedMuStd I A D i)
  have hcomp := hpartial.comp (Real.log (D.C i)) hinner
  have hcoef : (-I.excess i) * (I.R * I.T) = -(I.R * I.T * I.excess i) := by ring
  rw [← hcoef]
  change HasDerivAt (fun u : ℝ => I.gamma (Function.update I.mu i (shiftedMuStd I A D i + I.R * I.T * u)))
    ((-I.excess i) * (I.R * I.T)) (Real.log (D.C i))
  exact hcomp

/-- The Gibbs concentration formula for an ideal dilute solute:
`Γ_i = - (R T)^{-1} ∂γ / ∂ ln C_i`. -/
theorem surface_excess_from_concentration_slope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) :
    I.excess i = - concentrationLogSlope I A D i / (I.R * I.T) := by
  have hderiv : concentrationLogSlope I A D i = -(I.R * I.T * I.excess i) := by
    unfold concentrationLogSlope
    exact (concentration_log_derivative I A D i).deriv
  exact surface_excess_from_slope (RT_pos I) hderiv

/-- Sign of the concentration logarithmic slope versus the signed surface
excess. -/
theorem sign_of_concentration_slope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) :
    (concentrationLogSlope I A D i < 0 ↔ 0 < I.excess i) ∧
    (0 < concentrationLogSlope I A D i ↔ I.excess i < 0) ∧
    (concentrationLogSlope I A D i = 0 ↔ I.excess i = 0) := by
  have hderiv : concentrationLogSlope I A D i = -(I.R * I.T * I.excess i) := by
    unfold concentrationLogSlope
    exact (concentration_log_derivative I A D i).deriv
  exact sign_of_log_slope (RT_pos I) hderiv

/-! ## Binary solution and dividing-surface convention -/

/-- With a fixed dividing surface chosen so that the solvent surface excess
vanishes (`Γ_solvent = 0`), the Gibbs adsorption differential of a binary
solution reduces to the single-solute term. -/
theorem binary_zero_solvent_reduction
    (I : PlanarInterface (Fin 2)) (hzero : ZeroSolventExcess I) (v : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => I.gamma (I.mu + t • v))
      (-(I.excess soluteIndex * v soluteIndex)) 0 := by
  have hiso : HasGibbsAdsorptionDifferential I.gamma I.excess I.mu := I.isotherm
  have h := hiso v
  have hsum : (∑ i : Fin 2, I.excess i * v i) =
      I.excess soluteIndex * v soluteIndex := by
    have h0 : I.excess 0 = 0 := by
      simpa [ZeroSolventExcess, solventIndex] using hzero
    rw [Fin.sum_univ_two]
    simp [h0, soluteIndex]
  simpa [hsum] using h

/-- In the binary zero-solvent-excess convention, the solute activity
logarithmic derivative formula holds with the solvent term absent. -/
theorem binary_zero_solvent_solute_derivative
    (I : PlanarInterface (Fin 2)) (A : ActivityModel I)
    (hzero : ZeroSolventExcess I) :
    ZeroSolventExcess I ∧
    HasDerivAt (logActivitySlice I A soluteIndex)
      (-(I.R * I.T * I.excess soluteIndex)) (Real.log (A.activity soluteIndex)) := by
  exact ⟨hzero, activity_log_derivative I A soluteIndex⟩

/-! ## Main theorem -/

/-- Main Gibbs adsorption isotherm and surface-excess derivative theorem.

For a planar equilibrium interface `I` at fixed temperature and pressure, an
activity model `A` with `μ_i = μ_i° + R T ln a_i`, and an ideal dilute solute
relation `D` with `a_i = K_i C_i` and `C_i > 0`:

1. the logarithmic activity derivative of surface tension at fixed `T` and
   `μ_{j≠i}` equals `-R T Γ_i`;
2. the logarithmic concentration derivative at fixed `T`, `p`, `C_{j≠i}` equals
   `-R T Γ_i`;
3. both slopes give the signed surface excess `Γ_i = - (R T)^{-1} s_i`;
4. a negative logarithmic slope gives positive surface excess, and a positive
   logarithmic slope gives negative surface excess, under the same convention.

All assumptions are carried explicitly by `I`, `A`, and `D`; in particular the
dividing surface is fixed and `R > 0`, `T > 0`, `a_i > 0`, `C_i > 0`. -/
theorem gibbs_adsorption_derivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : PlanarInterface ι) (A : ActivityModel I)
    (D : DiluteConcentrationModel I A) (i : ι) :
    HasDerivAt (logActivitySlice I A i)
      (-(I.R * I.T * I.excess i)) (Real.log (A.activity i)) ∧
    HasDerivAt (logConcentrationSlice I A D i)
      (-(I.R * I.T * I.excess i)) (Real.log (D.C i)) ∧
    I.excess i = - activityLogSlope I A i / (I.R * I.T) ∧
    I.excess i = - concentrationLogSlope I A D i / (I.R * I.T) ∧
    (activityLogSlope I A i < 0 ↔ 0 < I.excess i) ∧
    (0 < activityLogSlope I A i ↔ I.excess i < 0) ∧
    (activityLogSlope I A i = 0 ↔ I.excess i = 0) ∧
    (concentrationLogSlope I A D i < 0 ↔ 0 < I.excess i) ∧
    (0 < concentrationLogSlope I A D i ↔ I.excess i < 0) ∧
    (concentrationLogSlope I A D i = 0 ↔ I.excess i = 0) := by
  have hact := activity_log_derivative I A i
  have hconc := concentration_log_derivative I A D i
  have hexcessAct := surface_excess_from_activity_slope I A i
  have hexcessConc := surface_excess_from_concentration_slope I A D i
  have hsignAct := sign_of_activity_slope I A i
  have hsignConc := sign_of_concentration_slope I A D i
  exact ⟨hact, hconc, hexcessAct, hexcessConc,
    hsignAct.1, hsignAct.2.1, hsignAct.2.2,
    hsignConc.1, hsignConc.2.1, hsignConc.2.2⟩

end

end GIBBSADS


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
