/-
  Proofs/RightInterface.lean — interface copy of theory TH-000178
  theory_no: TH-000178
  version: 1
  submission_id: sub_72c706aac6b5ef7413e23f9d
  Entry namespace: ACT
  Content copied verbatim from the accepted formalization (Definitions, Proofs,
  Statements, Theory); declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Dimensions

import ChemLean.Kernel.Units

import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Ring

/- ===== source: right/Definitions.lean ===== -/
/-!
# Fugacity coefficient and thermodynamic activity: definitions

This file formalizes a pure gas on one fixed isotherm.  Real numbers are
coherent-SI numerical values: pressure and fugacity are in pascals, molar
chemical potential in joules per mole, and molar volume in cubic metres per
mole.  The dimension tags and unit conventions reuse `kernel-1.0.0`.

The differential definition of fugacity is encoded without assuming any extra
primitive derivative for `Real.log ∘ fugacity`: at every positive pressure the
function `μ - R*T*log(f)` has derivative zero.  Together with the explicitly
 declared molar-volume derivative of `μ`, this entails the logarithmic fugacity
derivative proved in `Statements.lean`.
-/

namespace ACT

open ChemLean.Kernel
open Filter
open scoped Topology

noncomputable section

/-! ## Shared dimensions and conventions -/

/-- Dimension of the molar gas constant, $\mathrm{J\,mol^{-1}\,K^{-1}}$. -/
def molarGasConstantDim : Dimension := Dimension.molarEnergy - Dimension.temperature

/-- Dimension-tagged pressure values; calculus uses their real numerical values. -/
abbrev Pressure := Quantity Dimension.pressure

/-- Dimension-tagged fugacity values, with the same dimension as pressure. -/
abbrev Fugacity := Quantity Dimension.pressure

/-- Dimension-tagged molar chemical-potential values. -/
abbrev ChemicalPotential := Quantity Dimension.molarEnergy

/-- Dimension-tagged molar-volume values. -/
abbrev MolarVolume := Quantity Dimension.molarVolume

/-- Dimension-tagged molar gas-constant values. -/
abbrev MolarGasConstant := Quantity molarGasConstantDim

/-- Dimension-tagged dimensionless values, used for $\phi$, $Z$, and $a$. -/
abbrev DimensionlessQuantity := Quantity Dimension.dimensionless

/-- Unit and low-pressure reference convention for fugacity. -/
def fugacityConvention : QuantityConvention :=
  { symbol := "f"
    unit := "Pa"
    reference := "positive pure-gas fugacity at fixed T; f/P tends to 1 as P tends to 0 from above" }

/-- Unit and reference convention for the dimensionless fugacity coefficient. -/
def fugacityCoefficientConvention : QuantityConvention :=
  { symbol := "phi"
    unit := "1"
    reference := "phi = f/P on the same fixed pure-gas isotherm" }

/-- Unit and fixed-reference-pressure convention for thermodynamic activity. -/
def activityConvention : QuantityConvention :=
  { symbol := "a"
    unit := "1"
    reference := "a = f/P° with one fixed positive ideal-gas reference pressure P°" }

/-- Unit convention for the compression factor. -/
def compressionFactorConvention : QuantityConvention :=
  { symbol := "Z"
    unit := "1"
    reference := "Z = P*Vm/(R*T) at fixed T" }

/-- Unit convention for the positive molar gas constant. -/
def molarGasConstantConvention : QuantityConvention :=
  { symbol := "R"
    unit := "J mol^-1 K^-1"
    reference := "positive molar gas constant" }

/-! ## Pure-gas functions -/

/-- The dimensionless fugacity coefficient $\phi(P)=f(P)/P$. -/
def fugacityCoefficient (f : ℝ → ℝ) (P : ℝ) : ℝ := f P / P

/-- Dimensionless activity relative to the fixed reference pressure $P^\circ$. -/
def thermodynamicActivity (f : ℝ → ℝ) (Pstd P : ℝ) : ℝ := f P / Pstd

/-- The compression factor $Z(P)=P V_m(P)/(RT)$ on a fixed isotherm. -/
def compressionFactor (R T : ℝ) (Vm : ℝ → ℝ) (P : ℝ) : ℝ :=
  P * Vm P / (R * T)

/-- Residual molar volume $V_m-RT/P$, written using coherent-SI numerical values. -/
def residualMolarVolume (R T : ℝ) (Vm : ℝ → ℝ) (P : ℝ) : ℝ :=
  Vm P - R * T / P

/-- The residual-volume integrand $(Z(P)-1)/P$. -/
def residualVolumeIntegrand (Z : ℝ → ℝ) (P : ℝ) : ℝ := (Z P - 1) / P

/-! ## Explicit equilibrium pure-gas isotherm interface -/

/-- A pure real gas at fixed positive temperature.

The fields are part of the theorem interface, not hidden typeclass assumptions:
`molarVolume_deriv` is $(\partial\mu/\partial P)_T=V_m$;
`fugacity_differential` is $d\mu-RT\,d\log f=0$; and
`lowPressure_limit` is the one-sided ideal-gas limit $f/P\to1$.
All quantified pressure premises are restricted to $P>0$. -/
structure PureGasIsotherm where
  R : ℝ
  T : ℝ
  R_pos : 0 < R
  T_pos : 0 < T
  mu : ℝ → ℝ
  fugacity : ℝ → ℝ
  molarVolume : ℝ → ℝ
  fugacity_pos : ∀ {P : ℝ}, 0 < P → 0 < fugacity P
  molarVolume_deriv : ∀ {P : ℝ}, 0 < P → HasDerivAt mu (molarVolume P) P
  fugacity_differential : ∀ {P : ℝ}, 0 < P →
    HasDerivAt (fun p : ℝ => mu p - R * T * Real.log (fugacity p)) 0 P
  lowPressure_limit : Tendsto (fun p : ℝ => fugacity p / p) (𝓝[>] 0) (𝓝 1)

namespace PureGasIsotherm

/-- Fugacity coefficient associated with a pure-gas isotherm. -/
abbrev phi (G : PureGasIsotherm) : ℝ → ℝ := fugacityCoefficient G.fugacity

/-- Activity associated with a pure-gas isotherm and reference pressure. -/
abbrev activity (G : PureGasIsotherm) (Pstd : ℝ) : ℝ → ℝ :=
  thermodynamicActivity G.fugacity Pstd

/-- Compression factor associated with a pure-gas isotherm. -/
abbrev Z (G : PureGasIsotherm) : ℝ → ℝ :=
  compressionFactor G.R G.T G.molarVolume

/-- Residual-volume integrand associated with a pure-gas isotherm. -/
abbrev residualIntegrand (G : PureGasIsotherm) : ℝ → ℝ :=
  residualVolumeIntegrand G.Z

/-- The fixed-T standard chemical potential normalized at `Pstd`:
$\mu^\circ=\mu(P^\circ)-RT\log(f(P^\circ)/P^\circ)$.
The zero differential of $\mu-RT\log f$ makes this an integration constant. -/
def standardChemicalPotential (G : PureGasIsotherm) (Pstd : ℝ) : ℝ :=
  G.mu Pstd - G.R * G.T * Real.log (G.activity Pstd Pstd)

end PureGasIsotherm

end

end ACT

/- ===== source: right/Statements.lean ===== -/
/-!
# Fugacity coefficient and thermodynamic activity: statements and proofs

The pressure domain is always the positive real half-line.  The integral
statement uses Lebesgue interval integration and an explicit
`IntervalIntegrable` premise.  Its lower endpoint is handled by the fundamental
theorem of calculus with a one-sided limit, so no differentiability at `P = 0`
is asserted.
-/

namespace ACT

open ChemLean.Kernel
open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

/-- Positivity of $RT$ from the explicit gas-constant and temperature fields. -/
theorem RT_pos (G : PureGasIsotherm) : 0 < G.R * G.T :=
  mul_pos G.R_pos G.T_pos

/-- Positivity of the fugacity coefficient at positive pressure. -/
theorem fugacityCoefficient_pos (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P) :
    0 < G.phi P :=
  div_pos (G.fugacity_pos hP) hP

/-- Every pure-gas isotherm unpacks to all of its explicit mathematical premises. -/
theorem PureGasIsotherm.unpack (G : PureGasIsotherm) :
    0 < G.R ∧ 0 < G.T ∧
    (∀ {P : ℝ}, 0 < P → 0 < G.fugacity P) ∧
    (∀ {P : ℝ}, 0 < P → HasDerivAt G.mu (G.molarVolume P) P) ∧
    (∀ {P : ℝ}, 0 < P →
      HasDerivAt (fun p : ℝ => G.mu p - G.R * G.T * Real.log (G.fugacity p)) 0 P) ∧
    Tendsto (fun p : ℝ => G.fugacity p / p) (𝓝[>] 0) (𝓝 1) := by
  exact ⟨G.R_pos, G.T_pos, G.fugacity_pos, G.molarVolume_deriv,
    G.fugacity_differential, G.lowPressure_limit⟩

/-- The pressure derivative of $\log f$ is $V_m/(RT)$.

This is derived from the zero derivative of $\mu-RT\log f$ and
$(\partial\mu/\partial P)_T=V_m$, rather than assumed as a separate field. -/
theorem log_fugacity_derivative (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P) :
    HasDerivAt (fun p : ℝ => Real.log (G.fugacity p))
      (G.molarVolume P / (G.R * G.T)) P := by
  have hmu := G.molarVolume_deriv hP
  have hdiff := G.fugacity_differential hP
  have hscaled : HasDerivAt (fun p : ℝ => G.R * G.T * Real.log (G.fugacity p))
      (G.molarVolume P) P := by
    have h := hmu.sub hdiff
    change HasDerivAt
      (fun p : ℝ => G.mu p - (G.mu p - G.R * G.T * Real.log (G.fugacity p)))
      (G.molarVolume P - 0) P at h
    have hfun :
        (fun p : ℝ => G.mu p - (G.mu p - G.R * G.T * Real.log (G.fugacity p))) =
        (fun p : ℝ => G.R * G.T * Real.log (G.fugacity p)) := by
      funext p
      ring
    rw [hfun] at h
    simpa only [sub_zero] using h
  have hrt : G.R * G.T ≠ 0 := ne_of_gt (RT_pos G)
  have hlog := hscaled.const_mul (G.R * G.T)⁻¹
  have hfun :
      (fun p : ℝ => (G.R * G.T)⁻¹ * (G.R * G.T * Real.log (G.fugacity p))) =
      (fun p : ℝ => Real.log (G.fugacity p)) := by
    funext p
    rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul]
  rw [hfun] at hlog
  have hcoef : (G.R * G.T)⁻¹ * G.molarVolume P = G.molarVolume P / (G.R * G.T) := by
    rw [div_eq_mul_inv, mul_comm]
  rwa [hcoef] at hlog

/-- The residual-volume integrand is exactly $(V_m-RT/P)/(RT)$ at positive pressure. -/
theorem residualVolumeIntegrand_eq (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P) :
    G.residualIntegrand P = residualMolarVolume G.R G.T G.molarVolume P / (G.R * G.T) := by
  have hR : G.R ≠ 0 := ne_of_gt G.R_pos
  have hT : G.T ≠ 0 := ne_of_gt G.T_pos
  unfold PureGasIsotherm.residualIntegrand residualVolumeIntegrand
    PureGasIsotherm.Z compressionFactor residualMolarVolume
  field_simp [ne_of_gt hP, hR, hT]

/-- The pressure derivative of $\log\phi$ is $(Z-1)/P$. -/
theorem log_fugacityCoefficient_derivative (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P) :
    HasDerivAt (fun p : ℝ => Real.log (G.phi p)) ((G.Z P - 1) / P) P := by
  have hlogf := log_fugacity_derivative G hP
  have hlogP : HasDerivAt Real.log P⁻¹ P := Real.hasDerivAt_log (ne_of_gt hP)
  have hsub := hlogf.sub hlogP
  have heq : (fun p : ℝ => Real.log (G.phi p)) =ᶠ[𝓝 P]
      (fun p : ℝ => Real.log (G.fugacity p) - Real.log p) := by
    filter_upwards [Ioi_mem_nhds hP] with p hp
    simpa [fugacityCoefficient] using
      Real.log_div (ne_of_gt (G.fugacity_pos hp)) (ne_of_gt hp)
  have hd := hsub.congr_of_eventuallyEq heq
  have halgebra : G.molarVolume P / (G.R * G.T) - P⁻¹ = (G.Z P - 1) / P := by
    have hrt : G.R * G.T ≠ 0 := ne_of_gt (RT_pos G)
    unfold PureGasIsotherm.Z compressionFactor
    field_simp [ne_of_gt hP, hrt]
  rwa [halgebra] at hd

/-- The low-pressure fugacity limit implies $\log\phi(P)\to0$ as $P\to0^+$. -/
theorem log_fugacityCoefficient_tendsto_zero (G : PureGasIsotherm) :
    Tendsto (fun p : ℝ => Real.log (G.phi p)) (𝓝[>] 0) (𝓝 0) := by
  simpa [fugacityCoefficient] using
    Filter.Tendsto.log G.lowPressure_limit (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Exact residual-volume integral for the logarithmic fugacity coefficient.

The only analytical convergence premise is interval integrability of
$(Z(p)-1)/p$ on `0..P`; the lower endpoint value is supplied by the card's
one-sided limit $f/P\to1$. -/
theorem log_fugacityCoefficient_integral (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P)
    (hint : IntervalIntegrable G.residualIntegrand volume 0 P) :
    Real.log (G.phi P) = ∫ p in (0 : ℝ)..P, G.residualIntegrand p := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) P,
      HasDerivAt (fun p : ℝ => Real.log (G.phi p)) (G.residualIntegrand x) x := by
    intro x hx
    simpa [residualVolumeIntegrand] using log_fugacityCoefficient_derivative G hx.1
  have hb : Tendsto (fun p : ℝ => Real.log (G.phi p)) (𝓝[<] P)
      (𝓝 (Real.log (G.phi P))) := by
    exact (log_fugacityCoefficient_derivative G hP).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun p : ℝ => Real.log (G.phi p)) (f' := G.residualIntegrand)
    (fa := 0) (fb := Real.log (G.phi P)) hP hderiv hint
    (log_fugacityCoefficient_tendsto_zero G) hb
  symm
  simpa using h

/-- On a bounded positive-pressure interval, the zero derivative of
$\mu-RT\log f$ makes its endpoint values agree. -/
theorem fugacity_integration_constant_eq_of_le (G : PureGasIsotherm)
    {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) :
    G.mu Q - G.R * G.T * Real.log (G.fugacity Q) =
      G.mu P - G.R * G.T * Real.log (G.fugacity P) := by
  let c : ℝ → ℝ := fun p => G.mu p - G.R * G.T * Real.log (G.fugacity p)
  change c Q = c P
  have hcont : ContinuousOn c (Icc P Q) := by
    intro x hx
    have hxc : HasDerivAt c 0 x := by
      simpa [c] using G.fugacity_differential (hP.trans_le hx.1)
    exact hxc.continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo P Q, HasDerivAt c 0 x := by
    intro x hx
    simpa [c] using G.fugacity_differential (hP.trans hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := c) (f' := fun _ : ℝ => 0) hPQ hcont hderiv intervalIntegrable_const
  simp at h
  linarith

/-- The differential definition of fugacity makes $\mu-RT\log f$ a constant on
the entire positive-pressure half-line. -/
theorem fugacity_integration_constant (G : PureGasIsotherm)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    G.mu P - G.R * G.T * Real.log (G.fugacity P) =
      G.mu Q - G.R * G.T * Real.log (G.fugacity Q) := by
  rcases le_total P Q with hPQ | hQP
  · exact (fugacity_integration_constant_eq_of_le G hP hPQ).symm
  · exact fugacity_integration_constant_eq_of_le G hQ hQP

/-- With the standard chemical potential defined as the integration constant at
`Pstd`, the differential definition yields $\mu=\mu^\circ+RT\log a$. -/
theorem chemicalPotential_eq_standard_add_log_activity (G : PureGasIsotherm)
    {Pstd P : ℝ} (hPstd : 0 < Pstd) (hP : 0 < P) :
    G.mu P = G.standardChemicalPotential Pstd +
      G.R * G.T * Real.log (G.activity Pstd P) := by
  have hc := fugacity_integration_constant G hP hPstd
  have hlogP : Real.log (G.activity Pstd P) =
      Real.log (G.fugacity P) - Real.log Pstd := by
    exact Real.log_div (ne_of_gt (G.fugacity_pos hP)) (ne_of_gt hPstd)
  have hlogStd : Real.log (G.activity Pstd Pstd) =
      Real.log (G.fugacity Pstd) - Real.log Pstd := by
    exact Real.log_div (ne_of_gt (G.fugacity_pos hPstd)) (ne_of_gt hPstd)
  unfold PureGasIsotherm.standardChemicalPotential
  rw [hlogP, hlogStd]
  calc
    G.mu P = (G.mu P - G.R * G.T * Real.log (G.fugacity P)) +
        G.R * G.T * Real.log (G.fugacity P) := by ring
    _ = (G.mu Pstd - G.R * G.T * Real.log (G.fugacity Pstd)) +
        G.R * G.T * Real.log (G.fugacity P) := by rw [hc]
    _ = G.mu Pstd - G.R * G.T * (Real.log (G.fugacity Pstd) - Real.log Pstd) +
        G.R * G.T * (Real.log (G.fugacity P) - Real.log Pstd) := by ring

/-- On an ideal-gas isotherm ($Z=1$ at every positive pressure), the residual
interval integral vanishes and the low-pressure normalization gives $\phi=1$. -/
theorem idealGas_fugacityCoefficient_eq_one (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P)
    (hZ : ∀ {p : ℝ}, 0 < p → G.Z p = 1)
    (hint : IntervalIntegrable G.residualIntegrand volume 0 P) :
    G.phi P = 1 := by
  have hzero : EqOn G.residualIntegrand (fun _ : ℝ => 0) (uIcc (0 : ℝ) P) := by
    rw [uIcc_of_le hP.le]
    intro p hp
    rcases hp.1.eq_or_lt with hpzero | hppos
    · have hp : p = 0 := hpzero.symm
      subst p
      simp [residualVolumeIntegrand]
    · simp [residualVolumeIntegrand, hZ hppos]
  have hintzero : (∫ p in (0 : ℝ)..P, G.residualIntegrand p) = 0 := by
    rw [intervalIntegral.integral_congr hzero]
    simp
  have hlog := log_fugacityCoefficient_integral G hP hint
  rw [hintzero] at hlog
  calc
    G.phi P = Real.exp (Real.log (G.phi P)) :=
      (Real.exp_log (fugacityCoefficient_pos G hP)).symm
    _ = Real.exp 0 := by rw [hlog]
    _ = 1 := Real.exp_zero

/-- The coefficient identity $\phi=1$ at positive pressure is equivalent here to
$f(P)=P$ by cancellation of the positive denominator. -/
theorem fugacity_eq_pressure_of_phi_eq_one (G : PureGasIsotherm) {P : ℝ} (hP : 0 < P)
    (hphi : G.phi P = 1) : G.fugacity P = P := by
  change G.fugacity P / P = 1 at hphi
  exact (div_eq_one_iff_eq (ne_of_gt hP)).mp hphi

/-- Ideal-gas activity is $a(P)=P/P^\circ$, not a new constant-activity rule. -/
theorem idealGas_activity_eq (G : PureGasIsotherm) {Pstd P : ℝ} (hP : 0 < P)
    (hZ : ∀ {p : ℝ}, 0 < p → G.Z p = 1)
    (hint : IntervalIntegrable G.residualIntegrand volume 0 P) :
    G.activity Pstd P = P / Pstd := by
  have hphi := idealGas_fugacityCoefficient_eq_one G hP hZ hint
  have hf := fugacity_eq_pressure_of_phi_eq_one G hP hphi
  unfold PureGasIsotherm.activity thermodynamicActivity
  rw [hf]

/-- For every fixed positive reference pressure, ideal-gas activity is not
identically one: at $P=2P^\circ$ it equals $2$. -/
theorem idealGas_activity_not_identically_one (G : PureGasIsotherm)
    {Pstd : ℝ} (hPstd : 0 < Pstd)
    (hZ : ∀ {p : ℝ}, 0 < p → G.Z p = 1)
    (hint : ∀ {P : ℝ}, 0 < P → IntervalIntegrable G.residualIntegrand volume 0 P) :
    ∃ P : ℝ, 0 < P ∧ G.activity Pstd P ≠ 1 := by
  let P : ℝ := 2 * Pstd
  have hP : 0 < P := mul_pos (by norm_num) hPstd
  refine ⟨P, hP, ?_⟩
  rw [idealGas_activity_eq G hP hZ (hint hP)]
  have heq : P / Pstd = 2 := by
    dsimp [P]
    field_simp [ne_of_gt hPstd]
  rw [heq]
  norm_num

/-- The complete ideal-gas reduction: $Z=1$ implies $\phi=1$ and
$a=P/P^\circ$, and the latter is demonstrably not identically one. -/
theorem ideal_gas_fugacity_activity (G : PureGasIsotherm)
    {Pstd : ℝ} (hPstd : 0 < Pstd)
    (hZ : ∀ {p : ℝ}, 0 < p → G.Z p = 1)
    (hint : ∀ {P : ℝ}, 0 < P → IntervalIntegrable G.residualIntegrand volume 0 P) :
    (∀ {P : ℝ}, 0 < P → G.phi P = 1) ∧
    (∀ {P : ℝ}, 0 < P → G.activity Pstd P = P / Pstd) ∧
    (∃ P : ℝ, 0 < P ∧ G.activity Pstd P ≠ 1) := by
  exact ⟨fun hP => idealGas_fugacityCoefficient_eq_one G hP hZ (hint hP),
    fun hP => idealGas_activity_eq G hP hZ (hint hP),
    idealGas_activity_not_identically_one G hPstd hZ hint⟩

/-- Main real-gas relations on a fixed pure-gas isotherm.

Besides the two logarithmic pressure derivatives and the residual-volume
integral, the conjunction retains the card's fixed-standard-state chemical
potential relation $\mu=\mu^\circ+RT\log a$, with $\mu^\circ$ defined as the
integration constant at the fixed reference pressure. -/
theorem fugacity_coefficient_activity (G : PureGasIsotherm)
    {Pstd P : ℝ} (hPstd : 0 < Pstd) (hP : 0 < P)
    (hint : IntervalIntegrable G.residualIntegrand volume 0 P) :
    HasDerivAt (fun p : ℝ => Real.log (G.fugacity p))
      (G.molarVolume P / (G.R * G.T)) P ∧
    HasDerivAt (fun p : ℝ => Real.log (G.phi p)) ((G.Z P - 1) / P) P ∧
    Real.log (G.phi P) = ∫ p in (0 : ℝ)..P, G.residualIntegrand p ∧
    G.mu P = G.standardChemicalPotential Pstd +
      G.R * G.T * Real.log (G.activity Pstd P) := by
  exact ⟨log_fugacity_derivative G hP,
    log_fugacityCoefficient_derivative G hP,
    log_fugacityCoefficient_integral G hP hint,
    chemicalPotential_eq_standard_add_log_activity G hPstd hP⟩

end

end ACT

/- ===== source: right/Proofs/Witness.lean ===== -/
/-!
# A concrete ideal-gas witness and nontriviality checks

The witness uses coherent-SI numerical values `R = T = 1`, `f(P) = P`,
`μ(P) = log P`, and `Vm(P) = 1/P`.  It verifies every field of
`PureGasIsotherm`, including the one-sided low-pressure limit.  At reference
pressure `P° = 1`, evaluating activity at `P = 2` gives `a = 2`, so the
formalized model is inhabited and the activity nonconstancy claim is realized.
-/

namespace ACT

open ChemLean.Kernel
open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

/-- A fully explicit ideal-gas model satisfying all isotherm premises. -/
def idealGasIsotherm : PureGasIsotherm where
  R := 1
  T := 1
  R_pos := by norm_num
  T_pos := by norm_num
  mu := Real.log
  fugacity := fun P : ℝ => P
  molarVolume := fun P : ℝ => 1 / P
  fugacity_pos := by
    intro P hP
    exact hP
  molarVolume_deriv := by
    intro P hP
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hP)
  fugacity_differential := by
    intro P _hP
    have hfun :
        (fun p : ℝ => Real.log p - (1 : ℝ) * 1 * Real.log ((fun q : ℝ => q) p)) =
        (fun _ : ℝ => 0) := by
      funext p
      simp
    rw [hfun]
    exact hasDerivAt_const P 0
  lowPressure_limit := by
    have heq : (fun p : ℝ => p / p) =ᶠ[𝓝[>] 0] (fun _ : ℝ => 1) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact div_self (ne_of_gt hp)
    exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- The pure-gas isotherm interface is inhabited by the explicit ideal-gas model. -/
theorem pureGasIsotherm_nonempty : Nonempty PureGasIsotherm :=
  ⟨idealGasIsotherm⟩

/-- The witness has $Z(P)=1$ at every positive pressure. -/
theorem idealGasIsotherm_Z_eq_one {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.Z P = 1 := by
  change P * (1 / P) / (1 * 1) = 1
  field_simp [ne_of_gt hP]

/-- The witness's residual integrand vanishes at every real value (including the
inert endpoint value at zero), which makes the required convergence immediate. -/
theorem idealGasIsotherm_residualIntegrand_eq_zero :
    idealGasIsotherm.residualIntegrand = fun _ : ℝ => 0 := by
  funext P
  by_cases hP : P = 0
  · subst P
    simp [residualVolumeIntegrand]
  · have hZ : idealGasIsotherm.Z P = 1 := by
      change P * (1 / P) / (1 * 1) = 1
      field_simp [hP]
    simp [residualVolumeIntegrand, hZ]

/-- Interval integrability of the witness's residual-volume integrand. -/
theorem idealGasIsotherm_intervalIntegrable {P : ℝ} (_hP : 0 < P) :
    IntervalIntegrable idealGasIsotherm.residualIntegrand volume 0 P := by
  rw [idealGasIsotherm_residualIntegrand_eq_zero]
  exact intervalIntegrable_const

/-- The witness's standard chemical potential at `P° = 1` is zero. -/
theorem idealGasIsotherm_standardChemicalPotential :
    idealGasIsotherm.standardChemicalPotential 1 = 0 := by
  change Real.log 1 - (1 : ℝ) * 1 * Real.log (1 / 1) = 0
  simp

/-- The derived chemical-potential/activity relation specializes to the witness
with zero standard chemical potential. -/
theorem idealGasIsotherm_mu_activity {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.mu P =
      0 + idealGasIsotherm.R * idealGasIsotherm.T *
        Real.log (idealGasIsotherm.activity 1 P) := by
  rw [← idealGasIsotherm_standardChemicalPotential]
  exact chemicalPotential_eq_standard_add_log_activity idealGasIsotherm (by norm_num) hP

/-- The witness realizes the ideal-gas coefficient conclusion by applying the
proved general theorem, rather than by unfolding the target equality. -/
theorem idealGasIsotherm_phi_eq_one {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.phi P = 1 := by
  exact idealGas_fugacityCoefficient_eq_one idealGasIsotherm hP
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable hP)

/-- The complete ideal-gas theorem applies to the concrete witness. -/
theorem idealGasIsotherm_ideal_bundle :
    (∀ {P : ℝ}, 0 < P → idealGasIsotherm.phi P = 1) ∧
    (∀ {P : ℝ}, 0 < P → idealGasIsotherm.activity 1 P = P / 1) ∧
    (∃ P : ℝ, 0 < P ∧ idealGasIsotherm.activity 1 P ≠ 1) := by
  exact ideal_gas_fugacity_activity idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (fun hp => idealGasIsotherm_intervalIntegrable hp)

/-- The main real-gas theorem applies to the witness and yields the nontrivial
derivative value $1/2$ for $\log f$ at $P=2$. -/
theorem idealGasIsotherm_main_log_derivative :
    HasDerivAt (fun p : ℝ => Real.log (idealGasIsotherm.fugacity p)) (1 / 2) 2 := by
  have hmain := fugacity_coefficient_activity idealGasIsotherm
    (Pstd := 1) (P := 2) (by norm_num) (by norm_num)
    (idealGasIsotherm_intervalIntegrable (by norm_num))
  have hderiv := hmain.1
  change HasDerivAt (fun p : ℝ => Real.log p) ((1 / 2) / (1 * 1)) 2 at hderiv
  norm_num at hderiv
  exact hderiv

/-- At twice the unit reference pressure, the witness has activity $2\ne1$. -/
theorem idealGasIsotherm_activity_two_ne_one :
    idealGasIsotherm.activity 1 2 ≠ 1 := by
  rw [idealGas_activity_eq idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable (by norm_num))]
  norm_num

/-- A packaged nonemptiness and nonconstancy check: the ideal-gas isotherm is a
concrete inhabitant, its coefficient at `P = 2` is one, and its activity there
is two rather than one. -/
theorem idealGasIsotherm_nontriviality :
    idealGasIsotherm.phi 2 = 1 ∧
    idealGasIsotherm.activity 1 2 = 2 ∧
    idealGasIsotherm.activity 1 2 ≠ 1 := by
  refine ⟨idealGasIsotherm_phi_eq_one (by norm_num), ?_,
    idealGasIsotherm_activity_two_ne_one⟩
  rw [idealGas_activity_eq idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable (by norm_num))]
  norm_num

end

end ACT

/- ===== source: right/Proofs/Audit.lean ===== -/
#print axioms ACT.fugacity_coefficient_activity
#print axioms ACT.ideal_gas_fugacity_activity
#print axioms ACT.log_fugacity_derivative
#print axioms ACT.log_fugacityCoefficient_derivative
#print axioms ACT.log_fugacityCoefficient_integral
#print axioms ACT.fugacity_integration_constant
#print axioms ACT.chemicalPotential_eq_standard_add_log_activity
#print axioms ACT.residualVolumeIntegrand_eq
#print axioms ACT.pureGasIsotherm_nonempty
#print axioms ACT.idealGasIsotherm_nontriviality
#print axioms ACT.idealGasIsotherm_main_log_derivative

/- ===== source: right/Theory.lean ===== -/
/-!
# TH-000178 — Fugacity Coefficient and Thermodynamic Activity

The exported interface is in namespace `ACT`.  The primary theorem is
`ACT.fugacity_coefficient_activity`; the ideal-gas reduction is
`ACT.ideal_gas_fugacity_activity`.  All pressure derivatives are on the fixed
positive-temperature isotherm carried by `ACT.PureGasIsotherm`.
-/
