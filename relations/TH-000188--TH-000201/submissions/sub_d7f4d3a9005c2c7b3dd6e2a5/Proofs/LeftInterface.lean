/-
  Left interface: Cottrell Potential-Step Diffusion Current (TH-000188, version 1)

  theory_no: TH-000188
  version: 1
  submission_id: sub_9dc547ffa06e0e3d9915423e
  This file is a copy of the accepted left formalization (definitions, theorems
  and concrete witnesses), with only the local `import` lines removed so that the
  declarations can be imported together with the other interface.
  Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic


/-!
# Definitions for the Cottrell potential-step diffusion current (TH-000188)

The Theory Card describes a large planar electrode at `x = 0` in contact with a
semi-infinite quiescent solution `x ≥ 0`.  The electroactive species has bulk
concentration `c_b > 0` and constant diffusion coefficient `D > 0`.  The ideal
potential step imposes zero surface concentration for `t > 0`.  The error
function is defined by the integral formula on the card:
`erf z = 2 / √π * ∫_0^z exp(-s^2) ds`.

The profile, surface gradient, diffusion flux, current and accumulated charge
are defined explicitly below.  Unit conventions are carried by
`ChemLean.Kernel.QuantityConvention`, and the Faraday constant is taken from
`ChemLean.Kernel.PhysicalConstants` rather than reintroduced as a new constant.
-/

namespace COTTRELL

open Real MeasureTheory
open scoped Interval

noncomputable section

/-- The error function in the card's normalization:
`erf z = 2 / √π * ∫_0^z exp(-s^2) ds`. -/
def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2))

/-- Pointwise derivative of `erf`: `2 / √π * exp(-z^2)`. -/
def erfDeriv (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp (-(z ^ 2))

/-- Data of the planar semi-infinite diffusion-limited potential-step model.

`n` is the dimensionless number of electrons transferred per reaction event,
`A` is the planar electrode area, `cb` is the bulk concentration, and `D` is the
constant diffusion coefficient.  All positivity conditions are explicit fields;
`constants` supplies the Faraday constant `F` from the shared kernel. -/
structure CottrellModel where
  constants : ChemLean.Kernel.PhysicalConstants
  n : ℝ
  n_pos : 0 < n
  A : ℝ
  A_pos : 0 < A
  cb : ℝ
  cb_pos : 0 < cb
  D : ℝ
  D_pos : 0 < D
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "c(x,t), D, i(t), Q(t)"
    unit := "coherent SI: mol m^-3, m^2 s^-1, A, C"
    reference :=
      "planar electrode at x = 0; semi-infinite quiescent solution x >= 0; bulk concentration cb before the step" }

namespace CottrellModel

/-- Dimensionless diffusion similarity variable `u = x / (2 √(D t))`. -/
def diffusionArgument (M : CottrellModel) (x t : ℝ) : ℝ :=
  x / (2 * Real.sqrt (M.D * t))

/-- Concentration profile for `t > 0`: `c(x,t) = c_b erf(x / (2 √(D t)))`. -/
def interiorProfile (M : CottrellModel) (x t : ℝ) : ℝ :=
  M.cb * erf (M.diffusionArgument x t)

/-- Full concentration profile including the initial slice `t = 0`.

For `t > 0` this is the card's similarity solution.  At `t = 0` it realizes the
initial condition `c(x,0) = c_b` for `x > 0` together with the boundary value
`c(0,0) = 0`. -/
def profile (M : CottrellModel) (x t : ℝ) : ℝ :=
  if t = 0 then (if x = 0 then 0 else M.cb) else M.interiorProfile x t

/-- Surface concentration gradient at `x = 0`: `(∂c/∂x)_{x=0}`. -/
def surfaceGradient (M : CottrellModel) (t : ℝ) : ℝ :=
  deriv (fun x => M.profile x t) 0

/-- Diffusional flux magnitude `D (∂c/∂x)_{x=0}` in `mol m^-2 s^-1`. -/
def diffusionFlux (M : CottrellModel) (t : ℝ) : ℝ :=
  M.D * M.surfaceGradient t

/-- Faradaic current magnitude `i(t) = n F A D (∂c/∂x)_{x=0}`. -/
def current (M : CottrellModel) (t : ℝ) : ℝ :=
  M.n * M.constants.F * M.A * M.diffusionFlux t

/-- Accumulated faradaic charge `Q(t) = ∫_0^t i(τ) dτ`. -/
def charge (M : CottrellModel) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, M.current τ

/-- The time-independent coefficient in `i(t) √t`, equal in value to
`n F A c_b √(D/π)`. -/
def constantK (M : CottrellModel) : ℝ :=
  M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / Real.pi)

end CottrellModel

end

end COTTRELL



/-!
# Statements and proofs for the Cottrell equation (TH-000188)

The analytic core consists of:

* the error function `erf`, its derivative `erfDeriv`, and its limit `1` at
  `+∞` from the half-line Gaussian integral;
* the similarity profile `c(x,t) = c_b erf(x / (2 √(D t)))`, its boundary and
  initial values, its heat-equation identity `∂_t c = D ∂_xx c`, and its surface
  gradient;
* the Cottrell current law `i(t) = n F A c_b √(D / (π t))`, the constant
  `i(t) √t`, and the accumulated-charge law
  `Q(t) = 2 n F A c_b √(D t / π)`.
-/

namespace COTTRELL

open Real MeasureTheory Filter Set
open scoped Interval Topology

noncomputable section

/-! ## Error-function calculus -/

theorem erf_zero : erf 0 = 0 := by
  simp [erf]

theorem erfDeriv_zero : erfDeriv 0 = 2 / Real.sqrt Real.pi := by
  simp [erfDeriv]

/-- Fundamental theorem of calculus for the card's integral definition of `erf`. -/
theorem hasDerivAt_erf (z : ℝ) : HasDerivAt erf (erfDeriv z) z := by
  unfold erf erfDeriv
  have hcont : Continuous (fun s : ℝ => Real.exp (-(s ^ 2))) := by fun_prop
  have hInt : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, Real.exp (-(s ^ 2)))
      (Real.exp (-(z ^ 2))) z :=
    (hcont.integral_hasStrictDerivAt (0 : ℝ) z).hasDerivAt
  exact hInt.const_mul (2 / Real.sqrt Real.pi)

theorem hasDerivAt_erfDeriv (z : ℝ) :
    HasDerivAt erfDeriv
      (-(4 * z / Real.sqrt Real.pi) * Real.exp (-(z ^ 2))) z := by
  unfold erfDeriv
  have hneg : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * z)) z := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    exact hsq.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2)))
      (Real.exp (-(z ^ 2)) * (-(2 * z))) z := by
    have h := (Real.hasDerivAt_exp (-(z ^ 2))).comp z hneg
    simpa [Function.comp_def] using h
  have h := hexp.const_mul (2 / Real.sqrt Real.pi)
  convert h using 1
  ring

theorem erf_tendsto_atTop : Tendsto erf atTop (𝓝 1) := by
  have hInt : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2))) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num : (0 : ℝ) < 1)).integrableOn
  have hIoi : ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa using (integral_gaussian_Ioi (b := 1))
  have hT : Tendsto (fun z : ℝ => ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2)))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    simpa [hIoi] using
      (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (f := fun s : ℝ => Real.exp (-(s ^ 2)))
        hInt tendsto_id)
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := hsqrt_pos.ne'
  have hT2 := hT.const_mul (2 / Real.sqrt Real.pi)
  have hlim : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp [hsqrt_ne]
  rw [hlim] at hT2
  change Tendsto (fun z : ℝ => (2 / Real.sqrt Real.pi) *
    ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2))) atTop (𝓝 1)
  exact hT2

/-! ## Boundary and initial conditions -/

theorem profile_initial (M : CottrellModel) {x : ℝ} (hx : 0 < x) :
    M.profile x 0 = M.cb := by
  unfold CottrellModel.profile
  simp [hx.ne']

theorem profile_surface_zero (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.profile 0 t = 0 := by
  unfold CottrellModel.profile CottrellModel.interiorProfile CottrellModel.diffusionArgument
  rw [if_neg ht.ne']
  simp [erf_zero]

theorem profile_tendsto_atTop (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ => M.profile x t) atTop (𝓝 M.cb) := by
  have ht0 : t ≠ 0 := ht.ne'
  have hDt : 0 < M.D * t := mul_pos M.D_pos ht
  have hden_pos : 0 < 2 * Real.sqrt (M.D * t) := by positivity
  have harg : Tendsto (fun x : ℝ => x / (2 * Real.sqrt (M.D * t))) atTop atTop := by
    have h := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const
      (show 0 < (2 * Real.sqrt (M.D * t))⁻¹ by positivity)
    simpa [div_eq_mul_inv] using h
  have herf : Tendsto (fun x : ℝ => erf (x / (2 * Real.sqrt (M.D * t))))
      atTop (𝓝 1) := erf_tendsto_atTop.comp harg
  have h2 : Tendsto (fun x : ℝ => M.cb * erf (x / (2 * Real.sqrt (M.D * t))))
      atTop (𝓝 (M.cb * 1)) := herf.const_mul M.cb
  have h3 : Tendsto (fun x : ℝ => M.interiorProfile x t) atTop (𝓝 M.cb) := by
    simpa [CottrellModel.interiorProfile, CottrellModel.diffusionArgument] using h2
  refine h3.congr' ?_
  filter_upwards with x
  unfold CottrellModel.profile
  rw [if_neg ht0]

/-! ## Surface gradient and flux -/

theorem hasDerivAt_interiorProfile_x (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ => M.interiorProfile ξ t)
      (M.cb * erfDeriv (M.diffusionArgument x t) /
        (2 * Real.sqrt (M.D * t))) x := by
  have hDt : 0 < M.D * t := mul_pos M.D_pos ht
  have hsqrt_ne : Real.sqrt (M.D * t) ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
  have hlin : HasDerivAt (fun ξ : ℝ => M.diffusionArgument ξ t)
      (1 / (2 * Real.sqrt (M.D * t))) x := by
    unfold CottrellModel.diffusionArgument
    have h := (hasDerivAt_id x).div_const (2 * Real.sqrt (M.D * t))
    simpa [div_eq_mul_inv] using h
  have herf : HasDerivAt (fun ξ : ℝ => erf (M.diffusionArgument ξ t))
      (erfDeriv (M.diffusionArgument x t) *
        (1 / (2 * Real.sqrt (M.D * t)))) x := by
    have h := (hasDerivAt_erf (M.diffusionArgument x t)).comp x hlin
    simpa [Function.comp_def] using h
  have h := herf.const_mul M.cb
  simpa [CottrellModel.interiorProfile, div_eq_mul_inv, mul_assoc] using h

theorem hasDerivAt_profile_x (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ => M.profile ξ t)
      (M.cb * erfDeriv (M.diffusionArgument x t) /
        (2 * Real.sqrt (M.D * t))) x := by
  have hEq : (fun ξ : ℝ => M.profile ξ t) =
      fun ξ : ℝ => M.interiorProfile ξ t := by
    funext ξ
    unfold CottrellModel.profile
    rw [if_neg ht.ne']
  rw [hEq]
  exact hasDerivAt_interiorProfile_x M ht x

theorem surface_gradient_formula (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.surfaceGradient t = M.cb / Real.sqrt (Real.pi * M.D * t) := by
  unfold CottrellModel.surfaceGradient
  rw [(hasDerivAt_profile_x M ht 0).deriv]
  have hDt : 0 < M.D * t := mul_pos M.D_pos ht
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_Dt : 0 < Real.sqrt (M.D * t) := Real.sqrt_pos.mpr hDt
  have hsq : Real.sqrt (Real.pi * M.D * t) =
      Real.sqrt Real.pi * Real.sqrt (M.D * t) := by
    rw [show Real.pi * M.D * t = Real.pi * (M.D * t) by ring,
      Real.sqrt_mul Real.pi_pos.le]
  simp only [CottrellModel.diffusionArgument, zero_div, erfDeriv_zero]
  rw [hsq]
  field_simp [hsqrt_pi.ne', hsqrt_Dt.ne']

theorem diffusionFlux_formula (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.diffusionFlux t = M.cb * Real.sqrt (M.D / (Real.pi * t)) := by
  unfold CottrellModel.diffusionFlux
  rw [surface_gradient_formula M ht]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < M.D := M.D_pos
  have hden : 0 < Real.pi * t := by positivity
  have hval : M.D / Real.sqrt (Real.pi * M.D * t) =
      Real.sqrt (M.D / (Real.pi * t)) := by
    have hroot : 0 < Real.sqrt (Real.pi * M.D * t) :=
      Real.sqrt_pos.mpr (by positivity)
    have hleft_nonneg : 0 ≤ M.D / Real.sqrt (Real.pi * M.D * t) := by positivity
    have hright_nonneg : 0 ≤ Real.sqrt (M.D / (Real.pi * t)) := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hleft_nonneg hright_nonneg).mp
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * M.D * t)]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.D / (Real.pi * t))]
    field_simp [hD.ne', Real.pi_ne_zero, ht.ne']
  calc
    M.D * (M.cb / Real.sqrt (Real.pi * M.D * t))
        = M.cb * (M.D / Real.sqrt (Real.pi * M.D * t)) := by ring
    _ = M.cb * Real.sqrt (M.D / (Real.pi * t)) := by rw [hval]

/-! ## Cottrell current law -/

theorem current_formula (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.current t =
      M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / (Real.pi * t)) := by
  unfold CottrellModel.current
  rw [diffusionFlux_formula M ht]
  ring

theorem current_pos (M : CottrellModel) {t : ℝ} (ht : 0 < t) : 0 < M.current t := by
  rw [current_formula M ht]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF : 0 < M.constants.F := M.constants.F_pos
  have hD : 0 < M.D := M.D_pos
  have hn : 0 < M.n := M.n_pos
  have hA : 0 < M.A := M.A_pos
  have hcb : 0 < M.cb := M.cb_pos
  have hnFA : 0 < M.n * M.constants.F * M.A * M.cb := by positivity
  have hsqrt : 0 < Real.sqrt (M.D / (Real.pi * t)) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

theorem current_mul_sqrt_time (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.current t * Real.sqrt t = M.constantK := by
  rw [current_formula M ht]
  unfold CottrellModel.constantK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < M.D := M.D_pos
  have hDt : 0 < M.D / (Real.pi * t) := by positivity
  have hsqrt : Real.sqrt (M.D / (Real.pi * t)) * Real.sqrt t =
      Real.sqrt (M.D / Real.pi) := by
    rw [← Real.sqrt_mul hDt.le]
    congr 1
    field_simp [Real.pi_ne_zero, ht.ne']
  calc
    M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / (Real.pi * t)) *
        Real.sqrt t
        = M.n * M.constants.F * M.A * M.cb *
            (Real.sqrt (M.D / (Real.pi * t)) * Real.sqrt t) := by ring
    _ = M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / Real.pi) := by
      rw [hsqrt]

theorem current_antitone (M : CottrellModel) {t₁ t₂ : ℝ}
    (h₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂) :
    M.current t₂ ≤ M.current t₁ := by
  have h₂ : 0 < t₂ := lt_of_lt_of_le h₁ h₁₂
  rw [current_formula M h₂, current_formula M h₁]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < M.D := M.D_pos
  have hF : 0 < M.constants.F := M.constants.F_pos
  have hn : 0 < M.n := M.n_pos
  have hA : 0 < M.A := M.A_pos
  have hcb : 0 < M.cb := M.cb_pos
  have hpref : 0 < M.n * M.constants.F * M.A * M.cb := by positivity
  have harg : M.D / (Real.pi * t₂) ≤ M.D / (Real.pi * t₁) := by
    apply div_le_div_of_nonneg_left M.D_pos.le (by positivity : 0 < Real.pi * t₁)
    nlinarith
  have hsqrt : Real.sqrt (M.D / (Real.pi * t₂)) ≤
      Real.sqrt (M.D / (Real.pi * t₁)) := Real.sqrt_le_sqrt harg
  exact mul_le_mul_of_nonneg_left hsqrt hpref.le

theorem hasDerivAt_diffusionArgument_t (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ => M.diffusionArgument x τ)
      (-(M.diffusionArgument x t) / (2 * t)) t := by
  have hD : 0 < M.D := M.D_pos
  have hsqrtD_pos : 0 < Real.sqrt M.D := Real.sqrt_pos.mpr hD
  have hEq : (fun τ : ℝ => M.diffusionArgument x τ) =ᶠ[𝓝 t]
      fun τ : ℝ => (x / (2 * Real.sqrt M.D)) * τ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    unfold CottrellModel.diffusionArgument
    rw [Real.sqrt_mul hD.le]
    have hrpow : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
      rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num]
      rw [Real.rpow_div_two_eq_sqrt (-1) hτ.le, Real.rpow_neg_one]
    rw [hrpow]
    field_simp [(Real.sqrt_pos.mpr hτ).ne', hsqrtD_pos.ne']
  have hpow : HasDerivAt (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hbase : HasDerivAt (fun τ : ℝ =>
      (x / (2 * Real.sqrt M.D)) * τ ^ (-(1 / 2 : ℝ)))
      ((x / (2 * Real.sqrt M.D)) *
        ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1))) t :=
    hpow.const_mul _
  have hb2 := hbase.congr_of_eventuallyEq hEq
  convert hb2 using 1
  unfold CottrellModel.diffusionArgument
  have htpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_div_two_eq_sqrt (-1) ht.le, Real.rpow_neg_one]
  have htpow3 : t ^ (-(1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ * t⁻¹ := by
    rw [show -(1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) + (-1) by ring]
    rw [Real.rpow_add ht, Real.rpow_neg_one]
    rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_div_two_eq_sqrt (-1) ht.le, Real.rpow_neg_one]
  rw [Real.sqrt_mul hD.le, htpow3]
  field_simp [ht.ne', hD.ne', hsqrtD_pos.ne', (Real.sqrt_pos.mpr ht).ne']

theorem hasDerivAt_interiorProfile_t (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ => M.interiorProfile x τ)
      (-(M.cb * M.diffusionArgument x t / (Real.sqrt Real.pi * t)) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) t := by
  have hDt : 0 < M.D * t := mul_pos M.D_pos ht
  have harg := hasDerivAt_diffusionArgument_t M ht x
  have herf : HasDerivAt (fun τ : ℝ => erf (M.diffusionArgument x τ))
      (erfDeriv (M.diffusionArgument x t) *
        (-(M.diffusionArgument x t) / (2 * t))) t := by
    have h := (hasDerivAt_erf (M.diffusionArgument x t)).comp t harg
    simpa [Function.comp_def] using h
  have h := herf.const_mul M.cb
  have hEqFun : (fun τ : ℝ => M.interiorProfile x τ) =
      fun τ : ℝ => M.cb * erf (M.diffusionArgument x τ) := by
    funext τ; rfl
  rw [hEqFun]
  convert h using 1
  unfold erfDeriv
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_pi, ht.ne']

theorem hasDerivAt_profile_t (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ => M.profile x τ)
      (-(M.cb * M.diffusionArgument x t / (Real.sqrt Real.pi * t)) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) t := by
  have hEq : (fun τ : ℝ => M.profile x τ) =ᶠ[𝓝 t]
      fun τ : ℝ => M.interiorProfile x τ := by
    filter_upwards [eventually_ne_nhds ht.ne'] with τ hτ
    unfold CottrellModel.profile
    rw [if_neg hτ]
  exact (hasDerivAt_interiorProfile_t M ht x).congr_of_eventuallyEq hEq

theorem hasDerivAt_profile_xx (M : CottrellModel) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ)
      (-(M.cb * M.diffusionArgument x t /
          (Real.sqrt Real.pi * M.D * t)) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) x := by
  have hEqFun : (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) =
      fun ξ : ℝ => M.cb * erfDeriv (M.diffusionArgument ξ t) /
        (2 * Real.sqrt (M.D * t)) := by
    funext ξ
    exact (hasDerivAt_profile_x M ht ξ).deriv
  rw [hEqFun]
  have hEqFun2 : (fun ξ : ℝ => M.cb * erfDeriv (M.diffusionArgument ξ t) /
        (2 * Real.sqrt (M.D * t))) =
      fun ξ : ℝ => (M.cb / (2 * Real.sqrt (M.D * t))) *
        erfDeriv (M.diffusionArgument ξ t) := by
    funext ξ; ring
  rw [hEqFun2]
  have hDt : 0 < M.D * t := mul_pos M.D_pos ht
  have hsqrt_ne : Real.sqrt (M.D * t) ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
  have hlin : HasDerivAt (fun ξ : ℝ => M.diffusionArgument ξ t)
      (1 / (2 * Real.sqrt (M.D * t))) x := by
    unfold CottrellModel.diffusionArgument
    have h := (hasDerivAt_id x).div_const (2 * Real.sqrt (M.D * t))
    simpa [div_eq_mul_inv] using h
  have hchain : HasDerivAt (fun ξ : ℝ => erfDeriv (M.diffusionArgument ξ t))
      ((-(4 * M.diffusionArgument x t / Real.sqrt Real.pi) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) *
        (1 / (2 * Real.sqrt (M.D * t)))) x := by
    have h := (hasDerivAt_erfDeriv (M.diffusionArgument x t)).comp x hlin
    simpa [Function.comp_def] using h
  have h := hchain.const_mul (M.cb / (2 * Real.sqrt (M.D * t)))
  convert h using 1
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hD : 0 < M.D := M.D_pos
  field_simp [hsqrt_pi, hsqrt_ne, ht.ne', hD.ne']
  rw [Real.sq_sqrt hDt.le]
  ring


theorem profile_heat_equation (M : CottrellModel) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) :
    deriv (fun τ : ℝ => M.profile x τ) t =
      M.D * deriv (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) x := by
  have _ := hx
  rw [(hasDerivAt_profile_t M ht x).deriv]
  rw [show deriv (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) x =
      (-(M.cb * M.diffusionArgument x t /
          (Real.sqrt Real.pi * M.D * t)) *
        Real.exp (-(M.diffusionArgument x t) ^ 2)) from
    (hasDerivAt_profile_xx M ht x).deriv]
  have hD : 0 < M.D := M.D_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hD.ne', ht.ne', hsqrt_pi]

theorem integral_rpow_neg_half (t : ℝ) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, τ ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  have hcont : Continuous (fun τ : ℝ => 2 * Real.sqrt τ) :=
    continuous_const.mul continuous_sqrt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => 2 * Real.sqrt τ) (x ^ (-(1 / 2 : ℝ))) x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h := (Real.hasDerivAt_sqrt hxpos.ne').const_mul (2 : ℝ)
    convert h using 1
    rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num]
    rw [Real.rpow_div_two_eq_sqrt (-1) hxpos.le, Real.rpow_neg_one]
    field_simp [(Real.sqrt_pos.mpr hxpos).ne']
  have hint : IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) volume 0 t := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  have ha : Tendsto (fun τ : ℝ => 2 * Real.sqrt τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have hb : Tendsto (fun τ : ℝ => 2 * Real.sqrt τ) (𝓝[<] t)
      (𝓝 (2 * Real.sqrt t)) := by
    have h := (hcont.continuousAt (x := t)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio t))
    simpa using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun τ : ℝ => 2 * Real.sqrt τ)
    (f' := fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) ht hderiv hint ha hb
  simpa using h

theorem current_eq_constantK_mul_rpow (M : CottrellModel) {τ : ℝ} (hτ : 0 < τ) :
    M.current τ = M.constantK * τ ^ (-(1 / 2 : ℝ)) := by
  rw [current_formula M hτ]
  unfold CottrellModel.constantK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < M.D := M.D_pos
  have hs : Real.sqrt (M.D / (Real.pi * τ)) =
      Real.sqrt (M.D / Real.pi) * τ ^ (-(1 / 2 : ℝ)) := by
    have hrpow : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
      rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num]
      rw [Real.rpow_div_two_eq_sqrt (-1) hτ.le, Real.rpow_neg_one]
    rw [hrpow]
    have hdiv : M.D / (Real.pi * τ) = (M.D / Real.pi) / τ := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv, Real.sqrt_div (by positivity : 0 ≤ M.D / Real.pi), div_eq_mul_inv]
  rw [hs]
  ring

theorem charge_formula (M : CottrellModel) {t : ℝ} (ht : 0 < t) :
    M.charge t =
      2 * M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D * t / Real.pi) := by
  unfold CottrellModel.charge
  have hcongr : (∫ τ in (0 : ℝ)..t, M.current τ) =
      ∫ τ in (0 : ℝ)..t, M.constantK * τ ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro τ hτ
    exact current_eq_constantK_mul_rpow M hτ.1
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_neg_half t ht]
  unfold CottrellModel.constantK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < M.D := M.D_pos
  have hs : Real.sqrt (M.D / Real.pi) * Real.sqrt t =
      Real.sqrt (M.D * t / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ M.D / Real.pi)]
    congr 1
    field_simp [Real.pi_ne_zero]
  calc
    M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / Real.pi) *
        (2 * Real.sqrt t)
        = 2 * (M.n * M.constants.F * M.A * M.cb) *
            (Real.sqrt (M.D / Real.pi) * Real.sqrt t) := by ring
    _ = 2 * (M.n * M.constants.F * M.A * M.cb) *
          Real.sqrt (M.D * t / Real.pi) := by rw [hs]
    _ = 2 * M.n * M.constants.F * M.A * M.cb *
          Real.sqrt (M.D * t / Real.pi) := by ring


/-! ## Bundled Cottrell statement -/

theorem cottrell_equation (M : CottrellModel) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) :
    M.profile 0 t = 0 ∧
    (0 < x → M.profile x 0 = M.cb) ∧
    Tendsto (fun ξ : ℝ => M.profile ξ t) atTop (𝓝 M.cb) ∧
    deriv (fun τ : ℝ => M.profile x τ) t =
      M.D * deriv (fun ξ : ℝ => deriv (fun η : ℝ => M.profile η t) ξ) x ∧
    M.surfaceGradient t = M.cb / Real.sqrt (Real.pi * M.D * t) ∧
    M.current t =
      M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D / (Real.pi * t)) ∧
    M.current t * Real.sqrt t = M.constantK ∧
    M.charge t =
      2 * M.n * M.constants.F * M.A * M.cb * Real.sqrt (M.D * t / Real.pi) := by
  refine ⟨profile_surface_zero M ht,
    fun hx => profile_initial M hx,
    profile_tendsto_atTop M ht,
    profile_heat_equation M hx ht,
    surface_gradient_formula M ht,
    current_formula M ht,
    current_mul_sqrt_time M ht,
    charge_formula M ht⟩

end

end COTTRELL



/-!
# Concrete witness for TH-000188

The witness fixes a positive Faraday constant and unit model parameters
(`n = A = c_b = D = 1`, `F = 1`) and evaluates the Cottrell current and charge
laws, providing an explicit non-vacuity check for the main theorem.
-/

namespace COTTRELL

open Real MeasureTheory Filter Set
open scoped Interval Topology

noncomputable section

def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

def witnessModel : CottrellModel where
  constants := witnessConstants
  n := 1
  n_pos := by norm_num
  A := 1
  A_pos := by norm_num
  cb := 1
  cb_pos := by norm_num
  D := 1
  D_pos := by norm_num

theorem witness_current_at_one :
    witnessModel.current 1 = 1 / Real.sqrt Real.pi := by
  rw [current_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num

theorem witness_current_mul_sqrt_time :
    witnessModel.current 1 * Real.sqrt 1 = 1 / Real.sqrt Real.pi := by
  rw [current_mul_sqrt_time witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold CottrellModel.constantK witnessModel witnessConstants
  norm_num

theorem witness_charge_at_one :
    witnessModel.charge 1 = 2 / Real.sqrt Real.pi := by
  rw [charge_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num
  rw [div_eq_mul_inv]

theorem witness_surface_zero :
    witnessModel.profile 0 1 = 0 := by
  exact profile_surface_zero witnessModel (by norm_num : (0 : ℝ) < 1)

theorem witness_current_decay :
    witnessModel.current 4 < witnessModel.current 1 := by
  rw [current_formula witnessModel (by norm_num : (0 : ℝ) < 4),
    current_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr hsqrt
  nlinarith

theorem witness_bundle :
    witnessModel.profile 0 1 = 0 ∧
    witnessModel.current 1 = 1 / Real.sqrt Real.pi ∧
    witnessModel.charge 1 = 2 / Real.sqrt Real.pi ∧
    witnessModel.current 4 < witnessModel.current 1 :=
  ⟨witness_surface_zero, witness_current_at_one, witness_charge_at_one,
    witness_current_decay⟩

end

end COTTRELL

