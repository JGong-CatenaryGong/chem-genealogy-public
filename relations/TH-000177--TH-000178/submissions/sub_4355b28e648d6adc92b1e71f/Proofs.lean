/-
Relation TH-000177 → TH-000178 — auxiliary lemmas and proofs.

This file proves:
* the left second-moment identity `∫₀^∞ v² f(v) dv = 3 k_B T / m` from the
  accepted left theorem `ChemLean.MBD.speedDensityMT_rmsSpeed`;
* that the kinetic-pressure bridge premise forces `V_m(P) = RT/P`, i.e. `Z = 1`;
* the construction `bridgeIsotherm` realising `ACT.PureGasIsotherm` from the
  left Maxwell–Boltzmann data and the bridge premise;
* the composition with the right ideal-gas theorem
  `ACT.ideal_gas_fugacity_activity` (`φ = 1`, `a = P/P°`);
* the exclusion-point witness `nonIdealIsotherm` showing that the right
  interface alone does not force `Z = 1`;
* the concrete ideal-gas instance `witnessConstants` / `witnessIsotherm`.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel ChemLean.MBD ACT MeasureTheory Filter
open scoped Topology Interval

noncomputable section

/-! ## Left second moment in mass/temperature form -/

/-- The second moment of the left speed density read off from the accepted
left main theorem `ChemLean.MBD.speedDensityMT_rmsSpeed`: the square of the
root-mean-square speed equals the second moment. -/
theorem secondMoment_eq_rms (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v =
      (ChemLean.MBD.rmsSpeed C.kB m T) ^ 2 := by
  have hrms := ChemLean.MBD.speedDensityMT_rmsSpeed C.kB m T C.kB_pos hm hT
  have hnn : 0 ≤ ∫ v in Set.Ioi (0 : ℝ),
      v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro v hv
    have hv0 : 0 ≤ v := le_of_lt hv
    have hd : 0 ≤ ChemLean.MBD.speedDensityMT C.kB m T v := by
      unfold ChemLean.MBD.speedDensityMT
      exact ChemLean.MBD.speedDensity_nonneg _ v
        (ChemLean.MBD.mbParameter_pos C.kB m T C.kB_pos hm hT) hv0
    positivity
  rw [← hrms, Real.sq_sqrt hnn]

/-- The left second-moment identity in the physical mass/temperature form:
`∫₀^∞ v² f(v) dv = 3 k_B T / m`. -/
theorem secondMoment_eq (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v =
      3 * C.kB * T / m := by
  rw [secondMoment_eq_rms C m T hm hT]
  unfold ChemLean.MBD.rmsSpeed
  rw [Real.sq_sqrt (by have hk := C.kB_pos; positivity)]

/-! ## Consequences of the bridge premise -/

/-- Under the kinetic-pressure bridge and the kernel identity `R = N_A k_B`,
the molar volume equals the ideal-gas molar volume `RT/P`. -/
theorem vm_eq (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T)
    (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm) {P : ℝ} (hP : 0 < P) :
    Vm P = C.R * T / P := by
  have hmom := secondMoment_eq C m T hm hT
  have h := hV P hP
  have hRT : (1 / 3) * C.NA * m *
      ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v =
        C.R * T := by
    rw [hmom]
    have hR : C.R = C.NA * C.kB := C.R_eq
    rw [hR]
    field_simp [hm.ne', hT.ne']
  rw [hRT] at h
  rw [eq_div_iff hP.ne']
  rwa [mul_comm] at h

/-- The composed pure-gas isotherm: the right interface instantiated from the
left Maxwell–Boltzmann data under the kinetic-pressure bridge `hV`. -/
def bridgeIsotherm (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T)
    (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm) : ACT.PureGasIsotherm where
  R := C.R
  T := T
  R_pos := C.R_pos
  T_pos := hT
  mu := fun P => C.R * T * Real.log P
  fugacity := fun P => P
  molarVolume := Vm
  fugacity_pos := by
    intro P hP
    exact hP
  molarVolume_deriv := by
    intro P hP
    have hlog : HasDerivAt (fun p : ℝ => Real.log p) P⁻¹ P :=
      Real.hasDerivAt_log hP.ne'
    have hmul : HasDerivAt (fun p : ℝ => C.R * T * Real.log p) (C.R * T * P⁻¹) P :=
      hlog.const_mul (C.R * T)
    have hval : C.R * T * P⁻¹ = Vm P := by
      rw [vm_eq C m T hm hT Vm hV hP]
      ring
    rwa [hval] at hmul
  fugacity_differential := by
    intro P hP
    have hfun :
        (fun p : ℝ => C.R * T * Real.log p - C.R * T * Real.log ((fun q : ℝ => q) p)) =
          fun _ : ℝ => 0 := by
      funext p
      ring
    rw [hfun]
    exact hasDerivAt_const P (0 : ℝ)
  lowPressure_limit := by
    have heq : (fun p : ℝ => p / p) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact div_self (ne_of_gt hp)
    exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- The composed isotherm has compression factor `Z = 1` at every positive
pressure (the ideal-gas condition required by `ACT.ideal_gas_fugacity_activity`). -/
theorem bridgeIsotherm_Z_eq_one (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m) (hT : 0 < T)
    (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm) {P : ℝ} (hP : 0 < P) :
    (bridgeIsotherm C m T hm hT Vm hV).Z P = 1 := by
  have hVm := vm_eq C m T hm hT Vm hV hP
  have hRT : C.R * T ≠ 0 := (mul_pos C.R_pos hT).ne'
  change P * Vm P / (C.R * T) = 1
  rw [hVm]
  field_simp [hP.ne', hRT, C.R_pos.ne']

/-- Interval integrability of the residual integrand of the composed isotherm:
on `(0, P]` it is identically zero because `Z = 1`. -/
theorem bridgeIsotherm_residualIntegrand_intervalIntegrable (C : PhysicalConstants)
    (m T : ℝ) (hm : 0 < m) (hT : 0 < T) (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm)
    {P : ℝ} (hP : 0 < P) :
    IntervalIntegrable (bridgeIsotherm C m T hm hT Vm hV).residualIntegrand volume 0 P := by
  have hzero : Set.EqOn (bridgeIsotherm C m T hm hT Vm hV).residualIntegrand
      (fun _ : ℝ => (0 : ℝ)) (Set.uIoc 0 P) := by
    intro x hx
    simp only [Set.uIoc, min_eq_left hP.le, max_eq_right hP.le] at hx
    have hxpos : 0 < x := hx.1
    have hZ := bridgeIsotherm_Z_eq_one C m T hm hT Vm hV hxpos
    simp [ACT.PureGasIsotherm.residualIntegrand, ACT.residualVolumeIntegrand, hZ]
  exact (intervalIntegrable_congr hzero).mpr intervalIntegrable_const

/-- **Composition with the right ideal-gas theorem**: the composed isotherm
satisfies the hypotheses of `ACT.ideal_gas_fugacity_activity`, which yields
`φ = 1`, `a(P) = P/P°`, and non-constancy of activity. -/
theorem idealGas_branch_of_bridge (C : PhysicalConstants) (m T : ℝ) (hm : 0 < m)
    (hT : 0 < T) (Vm : ℝ → ℝ) (hV : bridgePremise C m T Vm)
    {Pstd : ℝ} (hPstd : 0 < Pstd) :
    (∀ ⦃P : ℝ⦄, 0 < P → (bridgeIsotherm C m T hm hT Vm hV).phi P = 1) ∧
      (∀ ⦃P : ℝ⦄, 0 < P → (bridgeIsotherm C m T hm hT Vm hV).activity Pstd P = P / Pstd) ∧
      (∃ P : ℝ, 0 < P ∧ (bridgeIsotherm C m T hm hT Vm hV).activity Pstd P ≠ 1) :=
  ACT.ideal_gas_fugacity_activity (bridgeIsotherm C m T hm hT Vm hV) hPstd
    (fun hP => bridgeIsotherm_Z_eq_one C m T hm hT Vm hV hP)
    (fun hP => bridgeIsotherm_residualIntegrand_intervalIntegrable C m T hm hT Vm hV hP)

/-! ## Exclusion point: the right interface alone admits non-ideal isotherms -/

/-- A concrete non-ideal isotherm satisfying every field of `ACT.PureGasIsotherm`:
`R = T = 1`, `μ(P) = ln P + P`, `f(P) = P exp P`, `V_m(P) = 1/P + 1`. -/
def nonIdealIsotherm : ACT.PureGasIsotherm where
  R := 1
  T := 1
  R_pos := by norm_num
  T_pos := by norm_num
  mu := fun P => Real.log P + P
  fugacity := fun P => P * Real.exp P
  molarVolume := fun P => 1 / P + 1
  fugacity_pos := by
    intro P hP
    exact mul_pos hP (Real.exp_pos P)
  molarVolume_deriv := by
    intro P hP
    have hlog : HasDerivAt (fun p : ℝ => Real.log p) P⁻¹ P := Real.hasDerivAt_log hP.ne'
    have hid : HasDerivAt (fun p : ℝ => p) 1 P := hasDerivAt_id' P
    have hadd := hlog.add hid
    have hval : P⁻¹ + 1 = 1 / P + 1 := by rw [one_div]
    rwa [hval] at hadd
  fugacity_differential := by
    intro P hP
    have hfun : (fun p : ℝ => (Real.log p + p) - 1 * 1 * Real.log (p * Real.exp p))
        =ᶠ[𝓝 P] (fun _ : ℝ => 0) := by
      filter_upwards [Ioi_mem_nhds hP] with p hp
      rw [Real.log_mul (ne_of_gt hp) (Real.exp_pos p).ne', Real.log_exp]
      ring
    exact (hasDerivAt_const P (0 : ℝ)).congr_of_eventuallyEq hfun
  lowPressure_limit := by
    have hexp : Tendsto (fun p : ℝ => Real.exp p) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hcont : ContinuousAt Real.exp (0 : ℝ) := Real.continuous_exp.continuousAt
      simpa [Real.exp_zero] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have heq : (fun p : ℝ => p * Real.exp p / p) =ᶠ[𝓝[>] (0 : ℝ)] (fun p : ℝ => Real.exp p) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp0 : (0 : ℝ) < p := hp
      field_simp [ne_of_gt hp0]
    exact Tendsto.congr' heq.symm hexp

theorem nonIdealIsotherm_Z_one : nonIdealIsotherm.Z 1 = 2 := by
  change (1 : ℝ) * (1 / 1 + 1) / (1 * 1) = 2
  norm_num

theorem nonIdealIsotherm_phi_one : nonIdealIsotherm.phi 1 = Real.exp 1 := by
  change (1 : ℝ) * Real.exp 1 / 1 = Real.exp 1
  ring

theorem nonIdealIsotherm_not_ideal :
    nonIdealIsotherm.Z 1 = 2 ∧ nonIdealIsotherm.phi 1 = Real.exp 1 ∧
      nonIdealIsotherm.Z 1 ≠ 1 ∧ nonIdealIsotherm.phi 1 ≠ 1 := by
  have hphi : nonIdealIsotherm.phi 1 ≠ 1 := by
    rw [nonIdealIsotherm_phi_one]
    intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp, Real.log_one] at hlog
    norm_num at hlog
  exact ⟨nonIdealIsotherm_Z_one, nonIdealIsotherm_phi_one, by rw [nonIdealIsotherm_Z_one]; norm_num, hphi⟩

/-! ## Concrete non-empty witness -/

/-- Concrete kernel constants: all constants equal to `1` (so `R = N_A k_B`). -/
def witnessConstants : PhysicalConstants where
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

/-- The concrete molar volume `V_m(P) = 1/P` satisfies the bridge premise for
`C = witnessConstants`, `m = 1`, `T = 1`. -/
theorem witnessBridge : bridgePremise witnessConstants 1 1 (fun P : ℝ => 1 / P) := by
  intro P hP
  have hmom := secondMoment_eq witnessConstants 1 1 (by norm_num) (by norm_num)
  rw [hmom]
  simp only [witnessConstants]
  field_simp [hP.ne']

/-- The concrete composed isotherm. -/
def witnessIsotherm : ACT.PureGasIsotherm :=
  bridgeIsotherm witnessConstants 1 1 (by norm_num) (by norm_num) (fun P : ℝ => 1 / P) witnessBridge

theorem witness_phi_two : witnessIsotherm.phi 2 = 1 := by
  have h := (idealGas_branch_of_bridge witnessConstants 1 1 (by norm_num) (by norm_num)
    (fun P : ℝ => 1 / P) witnessBridge (Pstd := 1) (by norm_num)).1 (P := 2) (by norm_num)
  simpa [witnessIsotherm] using h

theorem witness_activity_one_two : witnessIsotherm.activity 1 2 = 2 := by
  have h := (idealGas_branch_of_bridge witnessConstants 1 1 (by norm_num) (by norm_num)
    (fun P : ℝ => 1 / P) witnessBridge (Pstd := 1) (by norm_num)).2.1 (P := 2) (by norm_num)
  simpa [witnessIsotherm] using h

theorem witness_activity_two_ne_one : witnessIsotherm.activity 1 2 ≠ 1 := by
  rw [witness_activity_one_two]
  norm_num

end

end ChemRelation