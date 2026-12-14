import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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
