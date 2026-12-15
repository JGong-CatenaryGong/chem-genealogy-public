import Definitions
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statements: the ACT ↔ REGSOL conditional composition

The relation proved here is a *conditional composition*: the ACT normal form
`μ = μ° + R T log a` (a theorem about a pure gas on `P > 0`, proved in
`ACT.chemicalPotential_eq_standard_add_log_activity`) is instantiated on the
component-1 chemical potential of the `ChemLean.REGSOL` regular solution, where
the activity is *computed* (not assumed) as `a₁ = x exp(W (1-x)^2/(R T))`.  The
composition then yields

* the exact identity `g'' = R T/(1-x) · d/dx log a₁`, hence
* the spinodal criterion `g'' = 0` ⇔ the activity `a₁` is stationary, and the
  stability criterion `g'' > 0` ⇔ `a₁` is strictly increasing, and
* the boundary result (`distinguishability`): for a pure gas with positive molar
  volume the ACT activity is strictly increasing in pressure and can never be
  stationary, whereas the regular solution does have stationary activity below
  `T_c`.  So the two theories are *not* interchangeable; the composition holds
  only under the stated bridge.

Every goal is closed by the kernel: the file uses only the three standard Lean axioms,
contains no admitted subgoal, no user-declared axiom, no evaluation by compiled
`decide`, no `unsafe` code and no whole-library import.
-/

namespace ChemRelation

open ChemLean.Kernel
open ChemLean.REGSOL
open Filter

noncomputable section

/-! ## The partial molar construction and its reduction -/

/-- Bridge `B1`: the component-1 chemical potential is the partial molar Gibbs
energy `g + (1-x) g'` of the regular-solution molar Gibbs energy of mixing
(Gibbs–Duhem construction).  This is the *definition* `componentChemicalPotential`,
recorded here as the corresponding bridge premise. -/
theorem bridgePremise_partialMolar : bridgePremise .partialMolar :=
  fun _ _ _ _ _ => rfl

/-- Bridge `B2`: on `(0,1)` the partial molar Gibbs energy reduces to
`R T log x + W (1-x)^2`; the logarithmic composition term `R T log x` is exactly
the ideal-mixing part that the ACT normal form needs, and `W (1-x)^2` is the whole
excess part of component 1. -/
theorem componentChemicalPotential_eq (M : Model) (T x : ℝ) :
    componentChemicalPotential M T x = M.constants.R * T * Real.log x + M.W * (1 - x) ^ 2 := by
  unfold componentChemicalPotential mixingGibbs idealMixing interactionMixing entropyShape
    ChemLean.REGSOL.slope
  ring

/-- Bridge `B2`, packaged as the corresponding `bridgePremise`. -/
theorem bridgePremise_potentialReduction : bridgePremise .potentialReduction :=
  fun M T x _ _ => componentChemicalPotential_eq M T x

/-! ## Positivity and the logarithmic form of the component activity -/

/-- The constructed component activity is strictly positive on `x > 0`. -/
theorem componentActivity_pos (M : Model) (T : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < componentActivity M T x := by
  unfold componentActivity
  exact mul_pos hx (Real.exp_pos _)

/-- `log a₁ = log x + W (1-x)^2/(R T)` on `x > 0`. -/
theorem log_componentActivity (M : Model) (T : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.log (componentActivity M T x) = logComponentActivity M T x := by
  unfold componentActivity logComponentActivity
  rw [Real.log_mul (ne_of_gt hx) (Real.exp_ne_zero _), Real.log_exp]

/-- Bridge `B3`: the component chemical potential has the ACT normal form with
standard chemical potential `0` (pure-component, mixing-only convention) and the
positive activity `a₁ = x exp(W (1-x)^2/(R T))`. -/
theorem act_normal_form (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ} (hx : 0 < x) :
    componentChemicalPotential M T x =
      0 + M.constants.R * T * Real.log (componentActivity M T x) := by
  rw [componentChemicalPotential_eq, log_componentActivity M T hx]
  unfold logComponentActivity
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hT0 : T ≠ 0 := ne_of_gt hT
  field_simp [hR, hT0]
  ring

/-- Bridge `B3`, packaged as the corresponding `bridgePremise`. -/
theorem bridgePremise_activityNormalForm : bridgePremise .activityNormalForm :=
  fun M T hT x hx => act_normal_form M T hT hx.1

/-- Bridge `B4`: both theories use the same positive molar gas constant, whose
positivity is the kernel field `ChemLean.Kernel.PhysicalConstants.R_pos`. -/
theorem bridgePremise_sharedGasConstant : bridgePremise .sharedGasConstant :=
  fun M => M.constants.R_pos

/-- Bridge `B5`: the standard state is the pure component at the same temperature
and pressure, so that the standard chemical potential is `0` in the mixing-only
normalization, and the ACT decomposition is read with composition as the
independent variable.  It carries no additional numerical identification of
`μ°` between the two theories. -/
theorem bridgePremise_standardStateConvention : bridgePremise .standardStateConvention :=
  fun M T hT =>
    ⟨fun x hx => act_normal_form M T hT hx.1, fun x hx => componentActivity_pos M T hx.1⟩

/-! ## Derivative of the logarithmic activity -/

/-- Auxiliary: `d/dx (1-x)^2 = -2(1-x)`. -/
theorem hasDerivAt_one_sub_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ChemLean.REGSOL.hasDerivAt_one_sub x
  have h2 := h1.pow 2
  convert h2 using 1
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub, pow_one]
  ring

/-- The composition derivative of `log a₁` is the recorded slope
`1/x - 2 W (1-x)/(R T)`. -/
theorem hasDerivAt_logComponentActivity (M : Model) (T : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logComponentActivity M T) (logActivitySlope M T x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
  have hsq := hasDerivAt_one_sub_sq x
  have hc : HasDerivAt (fun y : ℝ => M.W * (1 - y) ^ 2 / (M.constants.R * T))
      (M.W * (-2 * (1 - x)) / (M.constants.R * T)) x :=
    (hsq.const_mul M.W).div_const (M.constants.R * T)
  have hsum := hlog.add hc
  have hval :
      x⁻¹ + M.W * (-2 * (1 - x)) / (M.constants.R * T) = logActivitySlope M T x := by
    unfold logActivitySlope
    rw [one_div]
    ring
  rw [← hval]
  exact hsum

/-- The composition derivative of `log a₁` where `a₁` is the exponential form. -/
theorem hasDerivAt_log_activity (M : Model) (T : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (componentActivity M T y)) (logActivitySlope M T x) x := by
  have h := hasDerivAt_logComponentActivity M T hx
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact log_componentActivity M T hy

/-! ## The key identity: curvature is the activity slope -/

/-- **Key identity.**  On `(0,1)` the curvature of the mixing free energy equals
`R T/(1-x)` times the composition derivative of `log a₁`:
$$g''(x,T)=\frac{RT}{1-x}\frac{\partial \log a_1}{\partial x}.$$ -/
theorem curvature_eq_RT_div_mul_slope (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    curvature M T x = M.constants.R * T / (1 - x) * logActivitySlope M T x := by
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
  unfold curvature logActivitySlope
  field_simp [hR, hT0, hx0, hx1]
  try ring

/-- The spinodal condition `g'' = 0` is exactly stationarity of the activity. -/
theorem curvature_eq_zero_iff_slope_eq_zero (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    curvature M T x = 0 ↔ logActivitySlope M T x = 0 := by
  rw [curvature_eq_RT_div_mul_slope M T hT hx]
  have hcoef : M.constants.R * T / (1 - x) ≠ 0 :=
    div_ne_zero (ne_of_gt (mul_pos M.constants.R_pos hT)) (by linarith [hx.2])
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hcoef
  · intro h
    rw [h, mul_zero]

/-- The stability condition `g'' > 0` is exactly strict increase of the activity. -/
theorem curvature_pos_iff_slope_pos (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < curvature M T x ↔ 0 < logActivitySlope M T x := by
  rw [curvature_eq_RT_div_mul_slope M T hT hx]
  have hcoef : 0 < M.constants.R * T / (1 - x) :=
    div_pos (mul_pos M.constants.R_pos hT) (by linarith [hx.2])
  exact mul_pos_iff_of_pos_left hcoef

/-- **Second-derivative form.**  Composing the REGSOL curvature formula
`ChemLean.REGSOL.curvature_formula` (`g'' = curvature`) with the activity identity
gives the second composition derivative of the mixing free energy directly as
`R T/(1-x)` times the activity slope. -/
theorem second_deriv_eq_RT_div_mul_slope (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (mixingGibbs M T)) x = M.constants.R * T / (1 - x) * logActivitySlope M T x := by
  rw [ChemLean.REGSOL.curvature_formula M T hx, curvature_eq_RT_div_mul_slope M T hT hx]

/-- **Critical temperature as activity criterion.**  At `W > 0` and `T > 0`, the
activity of the critical composition `x = 1/2` is stationary exactly at
`T = T_c = W/(2R)` (cite `ChemLean.REGSOL.critical_temperature_exact`). -/
theorem critical_temperature_iff_activity_stationary (M : Model) (hW : 0 < M.W) {T : ℝ}
    (hT : 0 < T) :
    (logActivitySlope M T (1 / 2) = 0 ↔ T = criticalTemperature M) := by
  rw [← curvature_eq_zero_iff_slope_eq_zero M T hT (by norm_num :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)]
  simpa [ChemLean.REGSOL.criticalComposition] using
    ChemLean.REGSOL.critical_temperature_exact M T

/-- **Spinodal ⇔ stationary activity** in derivative form. -/
theorem curvature_eq_zero_iff_activity_stationary (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    curvature M T x = 0 ↔
      HasDerivAt (fun y : ℝ => Real.log (componentActivity M T y)) 0 x := by
  rw [curvature_eq_zero_iff_slope_eq_zero M T hT hx]
  constructor
  · intro h
    simpa [h] using hasDerivAt_log_activity M T hx.1
  · intro h
    have huniq : logActivitySlope M T x = 0 :=
      (hasDerivAt_log_activity M T hx.1).unique h
    exact huniq

/-! ## The bridge is inhabited -/

/-- The three bridge obligations hold for every regular solution at `T > 0`. -/
theorem activityBridge (M : Model) (T : ℝ) (hT : 0 < T) : ActivityBridge M T where
  activity_pos := fun x hx => componentActivity_pos M T hx.1
  normal_form := fun x hx => act_normal_form M T hT hx.1
  log_deriv := fun x hx => hasDerivAt_log_activity M T hx.1

/-- Non-emptiness of the bridge structure. -/
theorem activityBridge_nonempty (M : Model) (T : ℝ) (hT : 0 < T) :
    Nonempty (ActivityBridge M T) :=
  ⟨activityBridge M T hT⟩

/-! ## The ACT side: activity is strictly increasing in pressure -/

/-- **ACT side.**  On a pure-gas isotherm the logarithmic activity derivative in
pressure is `V_m/(R T)`; it is the pressure analogue of `logActivitySlope`. -/
theorem act_log_activity_deriv (G : ACT.PureGasIsotherm) {Pstd P : ℝ} (hPstd : 0 < Pstd)
    (hP : 0 < P) :
    HasDerivAt (fun p : ℝ => Real.log (G.activity Pstd p)) (G.molarVolume P / (G.R * G.T)) P := by
  have hlog := ACT.log_fugacity_derivative G hP
  have hsub : HasDerivAt (fun p : ℝ => Real.log (G.fugacity p) - Real.log Pstd)
      (G.molarVolume P / (G.R * G.T)) P := hlog.sub_const (Real.log Pstd)
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hP] with p hp
  show Real.log (G.fugacity p / Pstd) = Real.log (G.fugacity p) - Real.log Pstd
  exact Real.log_div (ne_of_gt (G.fugacity_pos hp)) (ne_of_gt hPstd)

/-- With positive molar volume the ACT activity derivative is strictly positive. -/
theorem act_log_activity_deriv_pos (G : ACT.PureGasIsotherm) {Pstd P : ℝ} (hPstd : 0 < Pstd)
    (hP : 0 < P) (hVm : 0 < G.molarVolume P) :
    0 < G.molarVolume P / (G.R * G.T) :=
  div_pos hVm (ACT.RT_pos G)

/-- **Exclusion point.**  A pure gas with positive molar volume has *no* pressure
at which its activity is stationary: the ACT activity is strictly increasing. -/
theorem act_no_stationary_activity (G : ACT.PureGasIsotherm) {Pstd : ℝ} (hPstd : 0 < Pstd)
    {P : ℝ} (hP : 0 < P) (hVm : 0 < G.molarVolume P) :
    ¬ HasDerivAt (fun p : ℝ => Real.log (G.activity Pstd p)) 0 P := by
  intro hzero
  have hpos := act_log_activity_deriv_pos G hPstd hP hVm
  have huniq : (0 : ℝ) = G.molarVolume P / (G.R * G.T) :=
    hzero.unique (act_log_activity_deriv G hPstd hP)
  linarith

/-! ## The REGSOL side: stationary activity exists below `T_c` -/

/-- **REGSOL side.**  For `W > 0` and `0 < T < T_c` the spinodal composition
`x_+` has vanishing curvature and hence a stationary activity. -/
theorem regsol_activity_stationary_exists (M : Model) (hW : 0 < M.W) {T : ℝ} (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, curvature M T x = 0 ∧
      HasDerivAt (fun y : ℝ => Real.log (componentActivity M T y)) 0 x := by
  obtain ⟨⟨hmem, hzero⟩, -, -⟩ := ChemLean.REGSOL.spinodal_pair M hW hT0 hT
  refine ⟨spinodalUpper M T, hmem, hzero, ?_⟩
  have hslope : logActivitySlope M T (spinodalUpper M T) = 0 :=
    (curvature_eq_zero_iff_slope_eq_zero M T hT0 hmem).mp hzero
  simpa [hslope] using hasDerivAt_log_activity M T hmem.1

/-- **Distinguishability.**  Activity stationarity — the cross-theory reading of
the spinodal — is realized by the regular solution below `T_c` and is impossible
for a pure gas with positive molar volume.  The two theories therefore describe
distinguishable behaviours and cannot be identified; the content of the relation
is confined to the shared normal form and to the curvature identity. -/
theorem distinguishability_activity_stationarity :
    (∃ (M : Model) (T x : ℝ), 0 < M.W ∧ 0 < T ∧ T < criticalTemperature M ∧
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ curvature M T x = 0) ∧
    (∀ (G : ACT.PureGasIsotherm) (Pstd P : ℝ), 0 < Pstd → 0 < P → 0 < G.molarVolume P →
      ¬ HasDerivAt (fun p : ℝ => Real.log (G.activity Pstd p)) 0 P) := by
  refine ⟨⟨unitModel, 3 / 8, 3 / 4, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [unitModel, unitConstants]
  · norm_num
  · rw [unitModel_criticalTemperature]
    norm_num
  · norm_num
  · norm_num [curvature, unitModel, unitConstants]
  · intro G Pstd P hPstd hP hVm
    exact act_no_stationary_activity G hPstd hP hVm

/-! ## Concrete witnesses (rational arithmetic, no assumptions) -/

/-- Witness (spinodal): with `R = W = 1`, `T = 3/8` and `x = 3/4` the curvature
vanishes and the activity slope vanishes; the activity value is
`(3/4)·exp(1/6) > 0`. -/
theorem witness_spinodal_stationary :
    curvature unitModel (3 / 8) (3 / 4) = 0 ∧
      logActivitySlope unitModel (3 / 8) (3 / 4) = 0 ∧
        0 < componentActivity unitModel (3 / 8) (3 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [curvature, unitModel, unitConstants]
  · norm_num [logActivitySlope, unitModel, unitConstants]
  · have hexp : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have hval : componentActivity unitModel (3 / 8) (3 / 4) = 3 / 4 * Real.exp (1 / 6) := by
      unfold componentActivity unitModel unitConstants
      norm_num
    rw [hval]
    exact mul_pos (by norm_num) hexp

/-- Witness (stable): with `R = W = 1`, `T = 1` (above `T_c = 1/2`) and
`x = 1/2` the curvature is `2 > 0` and the activity slope is `1 > 0`. -/
theorem witness_stable_increasing :
    curvature unitModel 1 (1 / 2) = 2 ∧
      logActivitySlope unitModel 1 (1 / 2) = 1 ∧
        0 < curvature unitModel 1 (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [curvature, unitModel, unitConstants]
  · norm_num [logActivitySlope, unitModel, unitConstants]
  · norm_num [curvature, unitModel, unitConstants]

/-- Witness (ACT side): the ideal-gas isotherm of `TH-000178` has positive molar
volume `1/P`, so at `P = 2` its log-activity derivative is `1/2 > 0`. -/
theorem witness_act_activity_increasing :
    HasDerivAt (fun p : ℝ => Real.log (ACT.idealGasIsotherm.activity 1 p)) (1 / 2) 2 ∧
      0 < (1 / 2 : ℝ) := by
  have h := act_log_activity_deriv ACT.idealGasIsotherm (Pstd := 1) (P := 2)
    (by norm_num) (by norm_num)
  have h2 : HasDerivAt (fun p : ℝ => Real.log (ACT.idealGasIsotherm.activity 1 p))
      (1 / 2) 2 := by
    convert h using 1
    norm_num [ACT.idealGasIsotherm]
  exact ⟨h2, by norm_num⟩

/-! ## The main statement -/

/-- The bundled relation statement between `TH-000178` (`ACT`) and
`TH-000180` (`ChemLean.REGSOL`). -/
abbrev Statement : Prop :=
  -- (1) ACT's own normal form, as proved for a pure gas on `P > 0`
  (∀ (G : ACT.PureGasIsotherm) (Pstd : ℝ), 0 < Pstd →
      ACTNormalForm (Set.Ioi (0 : ℝ)) G.R G.T (G.standardChemicalPotential Pstd)
        G.mu (G.activity Pstd)) ∧
  -- (2) the regular solution inhabits the same normal form with a positive activity
  (∀ (M : Model) (T : ℝ), 0 < T → Nonempty (ActivityBridge M T)) ∧
  -- (3) the exact curvature identity `g'' = RT/(1-x) · d log a₁/dx`
  (∀ (M : Model) (T : ℝ), 0 < T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      curvature M T x = M.constants.R * T / (1 - x) * logActivitySlope M T x) ∧
  -- (3') the same identity for the literal second derivative, via `curvature_formula`
  (∀ (M : Model) (T : ℝ), 0 < T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (deriv^[2] (mixingGibbs M T)) x =
        M.constants.R * T / (1 - x) * logActivitySlope M T x) ∧
  -- (3'') the critical temperature is exactly where the critical-composition activity is stationary
  (∀ (M : Model), 0 < M.W → ∀ T : ℝ, 0 < T →
      (logActivitySlope M T (1 / 2) = 0 ↔ T = criticalTemperature M)) ∧
  -- (4) spinodal ⇔ stationary activity
  (∀ (M : Model) (T : ℝ), 0 < T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (curvature M T x = 0 ↔
        HasDerivAt (fun y : ℝ => Real.log (componentActivity M T y)) 0 x)) ∧
  -- (5) stability ⇔ activity strictly increasing
  (∀ (M : Model) (T : ℝ), 0 < T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (0 < curvature M T x ↔ 0 < logActivitySlope M T x)) ∧
  -- (6) ACT side: the activity is strictly increasing in pressure for `V_m > 0`
  (∀ (G : ACT.PureGasIsotherm) (Pstd P : ℝ), 0 < Pstd → 0 < P → 0 < G.molarVolume P →
      HasDerivAt (fun p : ℝ => Real.log (G.activity Pstd p)) (G.molarVolume P / (G.R * G.T)) P ∧
        0 < G.molarVolume P / (G.R * G.T)) ∧
  -- (7) exclusion: no stationary activity for a pure gas with `V_m > 0`
  (∀ (G : ACT.PureGasIsotherm) (Pstd P : ℝ), 0 < Pstd → 0 < P → 0 < G.molarVolume P →
      ¬ HasDerivAt (fun p : ℝ => Real.log (G.activity Pstd p)) 0 P) ∧
  -- (8) REGSOL side: stationary activity exists below `T_c`
  (∀ (M : Model) (T : ℝ), 0 < M.W → 0 < T → T < criticalTemperature M →
      ∃ x ∈ Set.Ioo (0 : ℝ) 1, curvature M T x = 0 ∧
        HasDerivAt (fun y : ℝ => Real.log (componentActivity M T y)) 0 x)

/-- **Main declaration `ChemRelation.Result`.**  The conditional composition
holds: ACT supplies the normal form, REGSOL supplies the free energy whose
partial molar construction realizes it, and the composed theory proves that the
spinodal of the regular solution is exactly the stationarity of the ACT-style
activity. -/
theorem Result : Statement :=
  ⟨fun G Pstd hPstd P hP => ACT.chemicalPotential_eq_standard_add_log_activity G hPstd hP,
   fun M T hT => activityBridge_nonempty M T hT,
   fun M T hT x hx => curvature_eq_RT_div_mul_slope M T hT hx,
   fun M T hT x hx => second_deriv_eq_RT_div_mul_slope M T hT hx,
   fun M hW T hT => critical_temperature_iff_activity_stationary M hW hT,
   fun M T hT x hx => curvature_eq_zero_iff_activity_stationary M T hT hx,
   fun M T hT x hx => curvature_pos_iff_slope_pos M T hT hx,
   fun G Pstd P hPstd hP hVm =>
     ⟨act_log_activity_deriv G hPstd hP, act_log_activity_deriv_pos G hPstd hP hVm⟩,
   fun G Pstd P hPstd hP hVm => act_no_stationary_activity G hPstd hP hVm,
   fun M T hW hT hT' => regsol_activity_stationary_exists M hW hT hT'⟩

end

end ChemRelation