/-
  INTERFACE COPY (right endpoint) — THEORY TH-000119, version 3.
  Clausius–Clapeyron Phase-Coexistence Equation (namespace `Clapeyron`).

  Provenance:
  * accepted formalization submission: sub_c07fd67e57c638d14085f408
  * repository path: theories/TH-000119/v3/submissions/sub_c07fd67e57c638d14085f408
  * repo commit: b405800f3c76104ae57d20237d9db5c98b9ae94b
  * accepted module: `Theory` (entry file Theory.lean)
  * accepted primary declaration: `Clapeyron.clapeyron_slope`

  Why a copy: both accepted artifacts declare their root module as `Theory`,
  so they cannot be imported simultaneously into one module tree without a
  module-name clash. Relation discipline v2 §3 permits a source-annotated
  interface copy. The declarations below are copied verbatim from the accepted
  artifact, with the same names, namespaces, signatures, and proof texts.

  Copied source files (concatenated, namespace wrappers removed):
  * `Definitions.lean` — `PhaseAlongCurve`, `Coexistence`, `entropyChange`,
    `volumeChange`, `vaporPressurePrimitive`;
  * `Statements.lean` — `IntegratedVaporPressureRelation`;
  * `Proofs/Main.lean` — `clapeyron_slope_unpacked`, `clapeyron_slope`,
    `clapeyron_slope_enthalpy`, `hasDerivAt_log_pressure_of_slope`,
    `vapor_pressure_log_derivative`, `hasDerivAt_vaporPressurePrimitive`,
    `constant_enthalpy_vapor_pressure`;
  * `Proofs/Nontriviality.lean` — the concrete witnesses
    `witness_clapeyron_slope`, `witness_phase_nonempty`,
    `witness_vapor_pressure_log_derivative`,
    `integratedWitness_log_derivative`,
    `witness_integrated_vapor_pressure`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Clapeyron

open ChemLean.Kernel

noncomputable section

/-- A phase on a coexistence pressure curve, with its composed chemical-potential
derivative given explicitly by the Gibbs--Duhem relations.
沿共存压力曲线的一相；化学势复合导数由 Gibbs--Duhem 关系显式给出。 -/
structure PhaseAlongCurve (pressure : ℝ → ℝ) where
  chemicalPotential : ℝ → ℝ → ℝ
  entropy : ℝ → ℝ
  volume : ℝ → ℝ
  hasDerivAt_chemicalPotential :
    ∀ {T slope : ℝ}, HasDerivAt pressure slope T →
      HasDerivAt (fun t => chemicalPotential t (pressure t))
        (-entropy T + volume T * slope) T

/-- Equality of chemical potentials along the complete coexistence curve.
整条共存曲线上两相化学势相等。 -/
def Coexistence (μα μβ : ℝ → ℝ → ℝ) (pressure : ℝ → ℝ) : Prop :=
  ∀ t, μα t (pressure t) = μβ t (pressure t)

/-- Entropy change in the direction from phase β to phase α.
按 β→α 方向计算的熵变。 -/
def entropyChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.entropy T - β.entropy T

/-- Volume change in the same β→α transition direction as `entropyChange`.
按与 `entropyChange` 相同的 β→α 相变方向计算的体积变化。 -/
def volumeChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.volume T - β.volume T

/-- An antiderivative used to integrate the constant-enthalpy vapor-pressure law.
用于积分恒定焓变蒸气压定律的一个原函数。 -/
noncomputable def vaporPressurePrimitive (R H : ℝ) (pressure : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.log (pressure T) + H / (R * T)

end

open ChemLean.Kernel

noncomputable section

/-- The two-point logarithmic relation stated on the Theory Card.
理论卡所述的两点对数关系。 -/
abbrev IntegratedVaporPressureRelation (C : PhysicalConstants) (pressure : ℝ → ℝ)
    (H T₁ T₂ : ℝ) : Prop :=
  Real.log (pressure T₂ / pressure T₁) =
    -H / C.R * (1 / T₂ - 1 / T₁)

end

open ChemLean.Kernel

noncomputable section

/-- Unpacked differential form of the coexistence argument.
共存论证的解包微分形式。 -/
theorem clapeyron_slope_unpacked
    {pressure : ℝ → ℝ} {μα μβ : ℝ → ℝ → ℝ}
    {Sα Sβ Vα Vβ T slope : ℝ}
    (hcoex : ∀ t, μα t (pressure t) = μβ t (pressure t))
    (hα : HasDerivAt (fun t => μα t (pressure t)) (-Sα + Vα * slope) T)
    (hβ : HasDerivAt (fun t => μβ t (pressure t)) (-Sβ + Vβ * slope) T)
    (hV : Vα - Vβ ≠ 0) :
    slope = (Sα - Sβ) / (Vα - Vβ) := by
  have hfun : (fun t => μα t (pressure t)) = (fun t => μβ t (pressure t)) :=
    funext hcoex
  have hderiv : -Sα + Vα * slope = -Sβ + Vβ * slope := by
    rw [hfun] at hα
    exact hα.unique hβ
  apply (eq_div_iff hV).2
  nlinarith

/-- The general Clausius--Clapeyron slope along a smooth coexistence curve.
光滑共存曲线上的一般 Clausius--Clapeyron 斜率。 -/
theorem clapeyron_slope {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure)
    {T slope : ℝ} (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence α.chemicalPotential β.chemicalPotential pressure)
    (hV : volumeChange α β T ≠ 0) :
    slope = entropyChange α β T / volumeChange α β T := by
  unfold entropyChange volumeChange
  apply clapeyron_slope_unpacked (pressure := pressure) (T := T) (slope := slope)
  · exact hcoex
  · exact α.hasDerivAt_chemicalPotential hp
  · exact β.hasDerivAt_chemicalPotential hp
  · exact hV

/-- The enthalpy form follows from ΔS = ΔH/T without changing the transition direction.
在不改变相变方向的情况下，由 ΔS=ΔH/T 得到焓形式。 -/
theorem clapeyron_slope_enthalpy {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure)
    {T slope H : ℝ} (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence α.chemicalPotential β.chemicalPotential pressure)
    (hV : volumeChange α β T ≠ 0) (hΔS : entropyChange α β T = H / T) :
    slope = H / (T * volumeChange α β T) := by
  rw [clapeyron_slope α β hp hcoex hV, hΔS, div_div]

/-- Chain rule conversion from pressure slope to logarithmic pressure slope.
把压力斜率经链式法则转换为对数压力斜率。 -/
theorem hasDerivAt_log_pressure_of_slope {pressure : ℝ → ℝ} {T slope R H : ℝ}
    (hp : HasDerivAt pressure slope T) (hp0 : pressure T ≠ 0)
    (hR : R ≠ 0) (hT : T ≠ 0)
    (hslope : slope = H / (T * (R * T / pressure T))) :
    HasDerivAt (fun t => Real.log (pressure t)) (H / (R * T ^ 2)) T := by
  have hlog : HasDerivAt (fun t => Real.log (pressure t)) ((pressure T)⁻¹ * slope) T :=
    (Real.hasDerivAt_log hp0).comp T hp
  convert hlog using 1
  rw [hslope]
  field_simp [hp0, hR, hT]

/-- Ideal-vapor and negligible-liquid-volume approximation, represented by the
exact model equality ΔV = RT/p inside the declared approximation model.
理想蒸气与忽略液体体积的近似，在声明的近似模型内以精确等式 ΔV=RT/p 表示。 -/
theorem vapor_pressure_log_derivative (C : PhysicalConstants) {pressure : ℝ → ℝ}
    (vapor liquid : PhaseAlongCurve pressure) {T slope H : ℝ}
    (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence vapor.chemicalPotential liquid.chemicalPotential pressure)
    (hΔS : entropyChange vapor liquid T = H / T)
    (hVapprox : volumeChange vapor liquid T = C.R * T / pressure T)
    (hT : 0 < T) (hpT : 0 < pressure T) :
    HasDerivAt (fun t => Real.log (pressure t)) (H / (C.R * T ^ 2)) T := by
  have hV : volumeChange vapor liquid T ≠ 0 := by
    rw [hVapprox]
    exact div_ne_zero (mul_ne_zero C.R_ne_zero (ne_of_gt hT)) (ne_of_gt hpT)
  have hslope := clapeyron_slope_enthalpy vapor liquid hp hcoex hV hΔS
  rw [hVapprox] at hslope
  exact hasDerivAt_log_pressure_of_slope hp (ne_of_gt hpT) C.R_ne_zero (ne_of_gt hT) hslope

/-- The displayed primitive has zero derivative wherever the logarithmic law holds.
在对数定律成立处，所给原函数的导数为零。 -/
theorem hasDerivAt_vaporPressurePrimitive {pressure : ℝ → ℝ} {R H T : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0)
    (hlog : HasDerivAt (fun t => Real.log (pressure t)) (H / (R * T ^ 2)) T) :
    HasDerivAt (vaporPressurePrimitive R H pressure) 0 T := by
  have hden : HasDerivAt (fun t : ℝ => R * t) R T := by
    simpa using (hasDerivAt_id T).const_mul R
  have hfrac := (hasDerivAt_const T H).div hden (mul_ne_zero hR hT)
  have hsum := hlog.add hfrac
  unfold vaporPressurePrimitive
  convert hsum using 1
  field_simp [hR, hT]
  ring

/-- Constant-enthalpy integration on a positive connected open domain containing both endpoints.
在包含两个端点的正温度连通开域上积分恒定焓变形式。 -/
theorem constant_enthalpy_vapor_pressure (C : PhysicalConstants) (pressure : ℝ → ℝ)
    (H T₁ T₂ : ℝ) (domain : Set ℝ) (hopen : IsOpen domain) (hconn : IsPreconnected domain)
    (hpos : ∀ t ∈ domain, 0 < t) (hT₁ : T₁ ∈ domain) (hT₂ : T₂ ∈ domain)
    (hp₁ : 0 < pressure T₁) (hp₂ : 0 < pressure T₂)
    (hlog : ∀ t, t ∈ domain →
      HasDerivAt (fun x => Real.log (pressure x)) (H / (C.R * t ^ 2)) t) :
    IntegratedVaporPressureRelation C pressure H T₁ T₂ := by
  have hprim : ∀ t, t ∈ domain → HasDerivAt (vaporPressurePrimitive C.R H pressure) 0 t :=
    fun t ht => hasDerivAt_vaporPressurePrimitive C.R_ne_zero
      (ne_of_gt (hpos t ht)) (hlog t ht)
  have hconst : vaporPressurePrimitive C.R H pressure T₂ =
      vaporPressurePrimitive C.R H pressure T₁ := by
    apply hopen.is_const_of_deriv_eq_zero hconn
    · intro t ht
      exact (hprim t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      exact (hprim t ht).deriv
    · exact hT₂
    · exact hT₁
  have hT₁pos : 0 < T₁ := hpos T₁ hT₁
  have hT₂pos : 0 < T₂ := hpos T₂ hT₂
  unfold vaporPressurePrimitive at hconst
  calc
    Real.log (pressure T₂ / pressure T₁) = Real.log (pressure T₂) - Real.log (pressure T₁) :=
      Real.log_div (ne_of_gt hp₂) (ne_of_gt hp₁)
    _ = H / (C.R * T₁) - H / (C.R * T₂) := by linarith
    _ = -H / C.R * (1 / T₂ - 1 / T₁) := by
      field_simp [C.R_ne_zero, ne_of_gt hT₁pos, ne_of_gt hT₂pos]
      ring

end

open ChemLean.Kernel

noncomputable section

/-- Positive mathematical constants used only by the concrete witnesses.
仅用于具体见证的正数学常数，不是物理常数的数值主张。 -/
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

/-- A nonconstant pressure curve with slope 2.
斜率为 2 的非常数压力曲线。 -/
def witnessPressure (t : ℝ) : ℝ := 2 * t

/-- A vapor-phase witness with S=1 and V=1/2.
熵为 1、体积为 1/2 的蒸气相见证。 -/
def witnessVapor : PhaseAlongCurve witnessPressure where
  chemicalPotential := fun t q => -t + (1 / 2 : ℝ) * q
  entropy := fun _ => 1
  volume := fun _ => 1 / 2
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    convert (hasDerivAt_id T).neg.add (hp.const_mul (1 / 2 : ℝ)) using 1
    · ext t
      rfl

/-- A liquid-phase witness with constant zero chemical potential, S=0 and V=0.
化学势恒为零、熵为 0、体积为 0 的液相见证。 -/
def witnessLiquid : PhaseAlongCurve witnessPressure where
  chemicalPotential := fun _ _ => 0
  entropy := fun _ => 0
  volume := fun _ => 0
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    simpa using (hasDerivAt_const T (0 : ℝ))

theorem witnessPressure_deriv (T : ℝ) : HasDerivAt witnessPressure 2 T := by
  convert (hasDerivAt_id T).const_mul (2 : ℝ) using 1
  · ext t
    rfl
  · norm_num

theorem witnessCoexistence :
    Coexistence witnessVapor.chemicalPotential witnessLiquid.chemicalPotential witnessPressure := by
  intro t
  change -t + (1 / 2 : ℝ) * (2 * t) = 0
  ring

theorem witnessVolumeChange_ne : volumeChange witnessVapor witnessLiquid 1 ≠ 0 := by
  norm_num [volumeChange, witnessVapor, witnessLiquid]

/-- The primary theorem is instantiated at a nonzero slope, not merely at a trivial model.
主定理在非零斜率模型上实例化，而非仅在平凡模型上检查。 -/
theorem witness_clapeyron_slope :
    (2 : ℝ) = entropyChange witnessVapor witnessLiquid 1 /
      volumeChange witnessVapor witnessLiquid 1 :=
  clapeyron_slope witnessVapor witnessLiquid (witnessPressure_deriv 1)
    witnessCoexistence witnessVolumeChange_ne

theorem witness_phase_nonempty : Nonempty (PhaseAlongCurve witnessPressure) :=
  ⟨witnessVapor⟩

/-- The ideal-vapor approximation yields a nonzero logarithmic derivative in the witness.
见证中的理想蒸气近似产生非零对数导数。 -/
theorem witness_vapor_pressure_log_derivative :
    HasDerivAt (fun t => Real.log (witnessPressure t)) 1 1 := by
  have h := vapor_pressure_log_derivative witnessConstants witnessVapor witnessLiquid
    (T := 1) (slope := 2) (H := 1) (witnessPressure_deriv 1) witnessCoexistence
    (by norm_num [entropyChange, witnessVapor, witnessLiquid])
    (by norm_num [volumeChange, witnessVapor, witnessLiquid, witnessConstants, witnessPressure])
    (by norm_num) (by norm_num [witnessPressure])
  simpa [witnessConstants] using h

/-- A positive pressure trajectory solving the constant-H logarithmic differential equation.
满足恒定 H 对数微分方程的正压力轨迹。 -/
noncomputable def integratedWitnessPressure (t : ℝ) : ℝ := Real.exp (-(t⁻¹))

theorem integratedWitness_log_derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (integratedWitnessPressure x))
      (1 / (witnessConstants.R * t ^ 2)) t := by
  convert ((hasDerivAt_id t).inv (ne_of_gt ht)).neg using 1
  · ext x
    simp [integratedWitnessPressure]
  · simp [witnessConstants, div_eq_mul_inv]

/-- The integrated theorem gives the nonzero value 1/2 between T₁=1 and T₂=2.
积分定理在 T₁=1、T₂=2 之间给出非零值 1/2。 -/
theorem witness_integrated_vapor_pressure :
    Real.log (integratedWitnessPressure 2 / integratedWitnessPressure 1) = 1 / 2 := by
  have h := constant_enthalpy_vapor_pressure witnessConstants integratedWitnessPressure
    1 1 2 (Set.Ioi 0) isOpen_Ioi (convex_Ioi 0).isPreconnected
    (fun _ ht => ht) (by norm_num) (by norm_num) (Real.exp_pos _) (Real.exp_pos _)
    (fun t ht => integratedWitness_log_derivative t ht)
  rw [h]
  norm_num [witnessConstants]

end

noncomputable section

/-- Entry-point restatement of the general coexistence theorem.
一般共存定理的入口重述。 -/
theorem clausius_clapeyron_phase_coexistence {pressure : ℝ → ℝ}
    (α β : PhaseAlongCurve pressure) {T slope : ℝ}
    (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence α.chemicalPotential β.chemicalPotential pressure)
    (hV : volumeChange α β T ≠ 0) :
    slope = entropyChange α β T / volumeChange α β T :=
  clapeyron_slope α β hp hcoex hV

end

end Clapeyron
