import Definitions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ESIPT two-state population network: statements and proofs (TH-000242)

The main results formalize the consequences stated in the theory card:

* the explicit normal and tautomer trajectories solve the irreversible
  two-state ODE system with the stated initial conditions;
* the tautomer trajectory is positive for `t > 0`, starts with a positive
  formation rate, and tends to zero as `t → ∞`;
* the integrated normal-to-tautomer transfer flux divided by `N0` is the
  branch yield `Y_T = k_PT / (k_N + k_PT)`;
* the integrated tautomer radiative flux equals the card's emitted-photon
  count `N_{γ,T} = (k_r / k_T) * N0 * Y_T`;
* for two isotopologues sharing `k_N` and `k_T`, a larger `k_PT` gives a
  strictly larger branch yield.

All hypotheses are explicit in the theorem statements.  No reverse proton
transfer, ground-state equilibrium, multiple tautomers, or aggregation
dependence is assumed.
-/

namespace ESIPT

open ChemLean.Kernel Filter MeasureTheory

open scoped Topology

noncomputable section

/-- Derivative of `t ↦ exp(-(a t))`. -/
theorem hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(a * s)))
      (-(a * Real.exp (-(a * t)))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(a * s)) (-a) t := by
    have h : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    convert h.neg using 1
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(a * s)))
      (Real.exp (-(a * t)) * (-a)) t := by
    have h := (Real.hasDerivAt_exp (-(a * t))).comp t hlin
    convert h using 1
    ext s
    rfl
  convert hexp using 1
  ring_nf

/-- The normal-form population `N(t)` satisfies `N' = -(k_N+k_PT) N`. -/
theorem normalPop_hasDerivAt (p : Params) (N0 t : ℝ) :
    HasDerivAt (fun s : ℝ => normalPop p N0 s)
      (-(Γ p) * normalPop p N0 t) t := by
  unfold normalPop
  have h := (hasDerivAt_exp_neg_mul (Γ p) t).const_mul N0
  convert h using 1
  ring_nf

/-- The tautomer population `T(t)` of the card satisfies
`T' = k_PT N - k_T T` when `Γ ≠ k_T`. -/
theorem tautomerPop_hasDerivAt (p : Params) (N0 : ℝ)
    (hne : Γ p ≠ p.k_T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => tautomerPop p N0 s)
      (p.k_PT * normalPop p N0 t - p.k_T * tautomerPop p N0 t) t := by
  have hden : Γ p - p.k_T ≠ 0 := sub_ne_zero.mpr hne
  have h1 := hasDerivAt_exp_neg_mul p.k_T t
  have h2 := hasDerivAt_exp_neg_mul (Γ p) t
  have h3 := h1.sub h2
  have h4 := h3.const_mul (N0 * p.k_PT)
  have h5 := h4.div_const (Γ p - p.k_T)
  unfold tautomerPop
  convert h5 using 1
  field_simp [hden]
  unfold normalPop Γ
  ring_nf

/-- Initial normal population. -/
theorem normalPop_zero (p : Params) (N0 : ℝ) : normalPop p N0 0 = N0 := by
  simp [normalPop]

/-- Initial tautomer population is zero. -/
theorem tautomerPop_zero (p : Params) (N0 : ℝ) : tautomerPop p N0 0 = 0 := by
  simp [tautomerPop]

/-- Positivity of the normal population. -/
theorem normalPop_pos (p : Params) (N0 : ℝ) (hN0 : 0 < N0) (t : ℝ) :
    0 < normalPop p N0 t := by
  unfold normalPop
  exact mul_pos hN0 (Real.exp_pos _)

/-- The normal population tends to zero at long times. -/
theorem normalPop_tendsto_zero (p : Params) (N0 : ℝ) :
    Tendsto (fun t : ℝ => normalPop p N0 t) atTop (𝓝 0) := by
  have hΓ : Tendsto (fun t : ℝ => Real.exp (-(Γ p * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop (Γ_pos p) tendsto_id)
  have h := hΓ.const_mul N0
  simpa [normalPop] using h

/-- The tautomer population is strictly positive at positive times. -/
theorem tautomerPop_pos (p : Params) (N0 : ℝ) (hN0 : 0 < N0)
    (hne : Γ p ≠ p.k_T) {t : ℝ} (ht : 0 < t) :
    0 < tautomerPop p N0 t := by
  have hN0k : 0 < N0 * p.k_PT := mul_pos hN0 p.hPT
  unfold tautomerPop
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hprod : Γ p * t < p.k_T * t := mul_lt_mul_of_pos_right hlt ht
    have hcoef : -(p.k_T * t) < -(Γ p * t) := neg_lt_neg hprod
    have hexp : Real.exp (-(p.k_T * t)) < Real.exp (-(Γ p * t)) :=
      Real.exp_lt_exp.mpr hcoef
    have hnum : N0 * p.k_PT * (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t))) < 0 :=
      mul_neg_of_pos_of_neg hN0k (sub_neg.mpr hexp)
    exact div_pos_of_neg_of_neg hnum (sub_neg.mpr hlt)
  · have hprod : p.k_T * t < Γ p * t := mul_lt_mul_of_pos_right hgt ht
    have hcoef : -(Γ p * t) < -(p.k_T * t) := neg_lt_neg hprod
    have hexp : Real.exp (-(Γ p * t)) < Real.exp (-(p.k_T * t)) :=
      Real.exp_lt_exp.mpr hcoef
    have hnum : 0 < N0 * p.k_PT * (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t))) :=
      mul_pos hN0k (sub_pos.mpr hexp)
    exact div_pos hnum (sub_pos.mpr hgt)

/-- The tautomer population tends to zero at long times. -/
theorem tautomerPop_tendsto_zero (p : Params) (N0 : ℝ) :
    Tendsto (fun t : ℝ => tautomerPop p N0 t) atTop (𝓝 0) := by
  have hT : Tendsto (fun t : ℝ => Real.exp (-(p.k_T * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop p.hT tendsto_id)
  have hΓ : Tendsto (fun t : ℝ => Real.exp (-(Γ p * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop (Γ_pos p) tendsto_id)
  have hsub : Tendsto (fun t : ℝ => Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t)))
      atTop (𝓝 (0 - 0)) := hT.sub hΓ
  have h := (hsub.const_mul (N0 * p.k_PT)).div_const (Γ p - p.k_T)
  simpa [tautomerPop] using h

/-- The tautomer trajectory satisfies the full ODE system of the card,
including both initial conditions. -/
theorem population_ode (p : Params) (N0 : ℝ) (_hN0 : 0 < N0) (hne : Γ p ≠ p.k_T) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => normalPop p N0 s)
      (-(Γ p) * normalPop p N0 t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => tautomerPop p N0 s)
      (p.k_PT * normalPop p N0 t - p.k_T * tautomerPop p N0 t) t) ∧
    normalPop p N0 0 = N0 ∧ tautomerPop p N0 0 = 0 :=
  ⟨fun t => normalPop_hasDerivAt p N0 t,
   fun t => tautomerPop_hasDerivAt p N0 hne t,
   normalPop_zero p N0,
   tautomerPop_zero p N0⟩

/-- Formation followed by decay: zero initial tautomer population, strictly
positive population at every positive time, positive initial formation
rate, and convergence to zero at long times. -/
theorem tautomerPop_formation_then_decay (p : Params) (N0 : ℝ)
    (hN0 : 0 < N0) (hne : Γ p ≠ p.k_T) :
    tautomerPop p N0 0 = 0 ∧
    (∀ t : ℝ, 0 < t → 0 < tautomerPop p N0 t) ∧
    Tendsto (fun t : ℝ => tautomerPop p N0 t) atTop (𝓝 0) ∧
    HasDerivAt (fun s : ℝ => tautomerPop p N0 s) (p.k_PT * N0) 0 ∧
    0 < p.k_PT * N0 := by
  refine ⟨tautomerPop_zero p N0, ?_, tautomerPop_tendsto_zero p N0, ?_, mul_pos p.hPT hN0⟩
  · intro t ht
    exact tautomerPop_pos p N0 hN0 hne ht
  · have h := tautomerPop_hasDerivAt p N0 hne 0
    convert h using 1
    simp [normalPop, tautomerPop]

/-- Algebraic form of the tautomer-population derivative used for the
eventual-decay sign analysis. -/
theorem tautomerPop_deriv_eq_bracket (p : Params) (N0 : ℝ)
    (hne : Γ p ≠ p.k_T) (t : ℝ) :
    p.k_PT * normalPop p N0 t - p.k_T * tautomerPop p N0 t =
      (N0 * p.k_PT / (Γ p - p.k_T)) * Real.exp (-(p.k_T * t)) *
        (Γ p * Real.exp (-((Γ p - p.k_T) * t)) - p.k_T) := by
  have hden : Γ p - p.k_T ≠ 0 := sub_ne_zero.mpr hne
  unfold normalPop tautomerPop
  field_simp [hden]
  ring_nf
  have hcomb : Real.exp (-(t * p.k_T)) * Real.exp (-(Γ p * t) + t * p.k_T) =
      Real.exp (-(Γ p * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hA3 : p.k_PT * N0 * Γ p * Real.exp (-(t * p.k_T)) *
        Real.exp (-(Γ p * t) + t * p.k_T) =
      p.k_PT * N0 * Γ p * Real.exp (-(Γ p * t)) := by
    rw [mul_assoc, hcomb]
  rw [hA3]

/-- Eventual decay: for sufficiently large times the tautomer population
derivative `k_PT N - k_T T` is strictly negative.  Together with the initial
positive formation rate this makes the phrase "formation followed by
decay" precise. -/
theorem tautomerPop_eventually_deriv_neg (p : Params) (N0 : ℝ)
    (hN0 : 0 < N0) (hne : Γ p ≠ p.k_T) :
    ∀ᶠ t : ℝ in atTop,
      p.k_PT * normalPop p N0 t - p.k_T * tautomerPop p N0 t < 0 := by
  have hpre : 0 < N0 * p.k_PT := mul_pos hN0 p.hPT
  have hexp_pos : ∀ t : ℝ, 0 < Real.exp (-(p.k_T * t)) := fun t => Real.exp_pos _
  have heq : ∀ t : ℝ,
      p.k_PT * normalPop p N0 t - p.k_T * tautomerPop p N0 t =
        (N0 * p.k_PT / (Γ p - p.k_T)) * Real.exp (-(p.k_T * t)) *
          (Γ p * Real.exp (-((Γ p - p.k_T) * t)) - p.k_T) :=
    tautomerPop_deriv_eq_bracket p N0 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : Γ p - p.k_T < 0 := sub_neg.mpr hlt
    have hδ : 0 < -(Γ p - p.k_T) := neg_pos.mpr hd
    have hExpRaw : Tendsto (fun t : ℝ => Real.exp ((-(Γ p - p.k_T)) * t))
        atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hδ tendsto_id)
    have hExp : Tendsto (fun t : ℝ => Real.exp (-((Γ p - p.k_T) * t)))
        atTop atTop := by
      have hEqFun : (fun t : ℝ => Real.exp (-((Γ p - p.k_T) * t))) =
          (fun t : ℝ => Real.exp ((-(Γ p - p.k_T)) * t)) := by
        funext t
        congr 1
        ring
      rw [hEqFun]
      exact hExpRaw
    have hEventually : ∀ᶠ t : ℝ in atTop,
        p.k_T / Γ p < Real.exp (-((Γ p - p.k_T) * t)) :=
      hExp.eventually (Filter.eventually_gt_atTop (p.k_T / Γ p))
    have hpre_neg : N0 * p.k_PT / (Γ p - p.k_T) < 0 :=
      div_neg_of_pos_of_neg hpre hd
    have hΓpos := Γ_pos p
    filter_upwards [hEventually] with t ht
    rw [heq t]
    have hBpos : 0 < Γ p * Real.exp (-((Γ p - p.k_T) * t)) - p.k_T := by
      have hmul : p.k_T < Γ p * Real.exp (-((Γ p - p.k_T) * t)) := by
        have h := mul_lt_mul_of_pos_left ht hΓpos
        have hcancel : Γ p * (p.k_T / Γ p) = p.k_T := by
          field_simp [ne_of_gt hΓpos]
        simpa [hcancel] using h
      exact sub_pos.mpr hmul
    have h1 : (N0 * p.k_PT / (Γ p - p.k_T)) * Real.exp (-(p.k_T * t)) < 0 :=
      mul_neg_of_neg_of_pos hpre_neg (hexp_pos t)
    exact mul_neg_of_neg_of_pos h1 hBpos
  · have hd : 0 < Γ p - p.k_T := sub_pos.mpr hgt
    have hExp : Tendsto (fun t : ℝ => Real.exp (-((Γ p - p.k_T) * t)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hd tendsto_id)
    have hB : Tendsto (fun t : ℝ =>
        Γ p * Real.exp (-((Γ p - p.k_T) * t)) - p.k_T) atTop (𝓝 (-p.k_T)) := by
      have h := (hExp.const_mul (Γ p)).sub_const p.k_T
      simpa using h
    have hEventually : ∀ᶠ t : ℝ in atTop,
        Γ p * Real.exp (-((Γ p - p.k_T) * t)) - p.k_T < 0 := by
      exact Filter.Tendsto.eventually_lt hB
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
        (by linarith [p.hT])
    have hpre_pos : 0 < N0 * p.k_PT / (Γ p - p.k_T) :=
      div_pos hpre hd
    filter_upwards [hEventually] with t ht
    rw [heq t]
    have h1 : 0 < (N0 * p.k_PT / (Γ p - p.k_T)) * Real.exp (-(p.k_T * t)) :=
      mul_pos hpre_pos (hexp_pos t)
    exact mul_neg_of_pos_of_neg h1 ht

/-- Integral of a decaying exponential over `(0, ∞)`. -/
theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(a * t))) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith : -a < 0) (0 : ℝ)
  have heq : (fun t : ℝ => Real.exp (-(a * t))) = (fun t : ℝ => Real.exp ((-a) * t)) := by
    funext t
    congr 1
    ring
  rw [heq, h]
  simp

/-- Integrability of a decaying exponential on `(0, ∞)`. -/
theorem integrable_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-(a * t)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith : -a < 0) (0 : ℝ)
  have heq : (fun t : ℝ => Real.exp (-(a * t))) = (fun t : ℝ => Real.exp ((-a) * t)) := by
    funext t
    congr 1
    ring
  simpa [IntegrableOn, heq] using h

/-- The integrated transfer flux from the normal state is `N0 * Y_T`. -/
theorem normalFlux_integral (p : Params) (N0 : ℝ) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), p.k_PT * normalPop p N0 t) =
      N0 * branchYield p := by
  have hInt : (∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(Γ p * t))) = 1 / Γ p :=
    integral_exp_neg_mul_Ioi (Γ_pos p)
  have hcongr : (fun t : ℝ => p.k_PT * normalPop p N0 t) =
      (fun t : ℝ => (p.k_PT * N0) * Real.exp (-(Γ p * t))) := by
    funext t
    unfold normalPop
    ring
  rw [hcongr, MeasureTheory.integral_const_mul, hInt]
  unfold branchYield
  field_simp [ne_of_gt (Γ_pos p)]

/-- The integrated transfer flux divided by `N0` is the branch yield. -/
theorem integrated_branch_yield (p : Params) (N0 : ℝ) (hN0 : 0 < N0) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), p.k_PT * normalPop p N0 t) / N0 =
      branchYield p := by
  rw [normalFlux_integral]
  field_simp [ne_of_gt hN0]

/-- The integrated tautomer population is `N0 * Y_T / k_T`. -/
theorem tautomerPop_integral (p : Params) (N0 : ℝ)
    (hne : Γ p ≠ p.k_T) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), tautomerPop p N0 t) =
      N0 * branchYield p / p.k_T := by
  have hden : Γ p - p.k_T ≠ 0 := sub_ne_zero.mpr hne
  have hIntT : Integrable (fun t : ℝ => Real.exp (-(p.k_T * t)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_exp_neg_mul_Ioi p.hT
  have hIntΓ : Integrable (fun t : ℝ => Real.exp (-(Γ p * t)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_exp_neg_mul_Ioi (Γ_pos p)
  have hsub : (∫ t : ℝ in Set.Ioi (0 : ℝ),
      (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t)))) =
      1 / p.k_T - 1 / Γ p := by
    rw [MeasureTheory.integral_sub hIntT hIntΓ,
      integral_exp_neg_mul_Ioi p.hT, integral_exp_neg_mul_Ioi (Γ_pos p)]
  have hcongr : (fun t : ℝ => tautomerPop p N0 t) =
      (fun t : ℝ => (N0 * p.k_PT / (Γ p - p.k_T)) *
        (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t)))) := by
    funext t
    unfold tautomerPop
    field_simp [hden]
  rw [hcongr, MeasureTheory.integral_const_mul, hsub]
  unfold branchYield
  field_simp [hden, ne_of_gt (Γ_pos p), ne_of_gt p.hT]

/-- The integrated tautomer radiative flux is the card's emitted-photon
count. -/
theorem photonCount_integral (p : Params) (N0 k_r : ℝ)
    (_hk_r_nonneg : 0 ≤ k_r) (_hk_r_le : k_r ≤ p.k_T)
    (hne : Γ p ≠ p.k_T) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), k_r * tautomerPop p N0 t) =
      photonCount p N0 k_r := by
  rw [MeasureTheory.integral_const_mul, tautomerPop_integral p N0 hne]
  unfold photonCount
  field_simp [ne_of_gt p.hT]

/-- Isotope comparison: two isotopologues sharing `k_N` and `k_T`, with the
heavier isotopologue having the larger proton-transfer rate, have strictly
larger tautomer branch yield. -/
theorem isotope_branchYield (p_D p_H : Params)
    (hkN : p_D.k_N = p_H.k_N) (_hkT : p_D.k_T = p_H.k_T)
    (hkPT : p_D.k_PT < p_H.k_PT) :
    branchYield p_D < branchYield p_H := by
  rw [branchYield, branchYield,
    div_lt_div_iff₀ (Γ_pos p_D) (Γ_pos p_H)]
  unfold Γ
  rw [hkN]
  have hdiff : 0 < p_H.k_N * (p_H.k_PT - p_D.k_PT) :=
    mul_pos p_H.hN (sub_pos.mpr hkPT)
  nlinarith [hdiff]

/-- Integrated yield and photon-count main theorem: under the card's
positivity, radiative-rate, and non-degeneracy hypotheses, the normalized
transfer flux is `Y_T` and the integrated tautomer radiative flux is
`(k_r / k_T) * N0 * Y_T`. -/
theorem integrated_yield_and_photon_count (p : Params) (N0 : ℝ)
    (hN0 : 0 < N0) (k_r : ℝ) (hk_r_nonneg : 0 ≤ k_r)
    (hk_r_le : k_r ≤ p.k_T) (hne : Γ p ≠ p.k_T) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), p.k_PT * normalPop p N0 t) / N0 =
      branchYield p ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ), k_r * tautomerPop p N0 t) =
      photonCount p N0 k_r :=
  ⟨integrated_branch_yield p N0 hN0,
   photonCount_integral p N0 k_r hk_r_nonneg hk_r_le hne⟩

end

end ESIPT
