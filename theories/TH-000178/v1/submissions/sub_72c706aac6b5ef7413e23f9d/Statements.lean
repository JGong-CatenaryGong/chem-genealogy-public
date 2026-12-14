import Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
