/-
  Relation interface copy — RIGHT theory TH-000119 (Clausius–Clapeyron
  Phase-Coexistence Equation), version 3, submission
  sub_c07fd67e57c638d14085f408.

  Source: theories/TH-000119/v3/submissions/sub_c07fd67e57c638d14085f408.
  The declarations are copied verbatim from `Definitions.lean`,
  `Statements.lean`, `Proofs/Main.lean` and `Proofs/Nontriviality.lean` of
  that artifact; names and signatures are unchanged.  The aggregate imports
  (`import Statements`, `import Proofs.Main`, ...) are replaced by a
  self-contained verbatim union.  Nothing is added to the right theory.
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

/- ── verbatim from TH-000119 Definitions.lean ── -/

structure PhaseAlongCurve (pressure : ℝ → ℝ) where
  chemicalPotential : ℝ → ℝ → ℝ
  entropy : ℝ → ℝ
  volume : ℝ → ℝ
  hasDerivAt_chemicalPotential :
    ∀ {T slope : ℝ}, HasDerivAt pressure slope T →
      HasDerivAt (fun t => chemicalPotential t (pressure t))
        (-entropy T + volume T * slope) T

def Coexistence (μα μβ : ℝ → ℝ → ℝ) (pressure : ℝ → ℝ) : Prop :=
  ∀ t, μα t (pressure t) = μβ t (pressure t)

def entropyChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.entropy T - β.entropy T

def volumeChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.volume T - β.volume T

noncomputable def vaporPressurePrimitive (R H : ℝ) (pressure : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.log (pressure T) + H / (R * T)

/- ── verbatim from TH-000119 Statements.lean ── -/

abbrev IntegratedVaporPressureRelation (C : PhysicalConstants) (pressure : ℝ → ℝ)
    (H T₁ T₂ : ℝ) : Prop :=
  Real.log (pressure T₂ / pressure T₁) =
    -H / C.R * (1 / T₂ - 1 / T₁)

/- ── verbatim from TH-000119 Proofs/Main.lean ── -/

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

theorem clapeyron_slope_enthalpy {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure)
    {T slope H : ℝ} (hp : HasDerivAt pressure slope T)
    (hcoex : Coexistence α.chemicalPotential β.chemicalPotential pressure)
    (hV : volumeChange α β T ≠ 0) (hΔS : entropyChange α β T = H / T) :
    slope = H / (T * volumeChange α β T) := by
  rw [clapeyron_slope α β hp hcoex hV, hΔS, div_div]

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

end Clapeyron
