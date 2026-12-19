/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000242
  version: 1
  submission_id: sub_7f1ea52d1cae4f3544ee03c4
  repo_commit: 25a0205e59cfac1d81b4fc262b521f5aace5ad52

  Source: accepted formalization of "Excited-State Intramolecular Proton Transfer Population and Isotope-Dependent Yield".  Import lines removed and
  the source files concatenated in dependency order, so the union compiles as
  one module.  Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- ===== Definitions.lean ===== -/


/-!
# ESIPT two-state population network: definitions (TH-000242)

This file defines the irreversible two-state excited-state intramolecular
proton-transfer (ESIPT) population network used in the theory card.  `N(t)`
is the normal-form excited-state population, `T(t)` the tautomer excited-state
population, and `k_N`, `k_PT`, `k_T` are the normal-state loss, irreversible
proton-transfer, and tautomer-loss first-order rate constants, respectively.
All rates are positive.  The integrated tautomer branch yield is
`ESIPT.branchYield p = k_PT / (k_N + k_PT)`.  The tautomer radiative rate
`k_r` (the card's `k_{T,r}`) is supplied explicitly to the photon-count
definition, with the physical bounds stated in the theorems that use it.

Units: populations are treated as dimensionless real amounts (the initial
normal population is `N0`); the first-order rate constants carry units of
inverse time (`s⁻¹`).  The shared kernel `QuantityConvention` from
`ChemLean.Kernel.Units` records this convention.
-/

namespace ESIPT

open ChemLean.Kernel

noncomputable section

/-- Positive first-order rate constants of the irreversible two-state ESIPT
network.  `k_N` is the normal-state loss rate, `k_PT` the irreversible
proton-transfer rate, and `k_T` the tautomer loss rate. -/
structure Params where
  k_N : ℝ
  k_PT : ℝ
  k_T : ℝ
  hN : 0 < k_N
  hPT : 0 < k_PT
  hT : 0 < k_T

/-- Total first-order loss rate of the normal excited state,
\[
\Gamma = k_N + k_{PT}.
\] -/
def Γ (p : Params) : ℝ := p.k_N + p.k_PT

/-- Integrated tautomer branch yield, `Y_T = k_PT / (k_N + k_PT)`. -/
def branchYield (p : Params) : ℝ := p.k_PT / Γ p

/-- Normal-form excited-state population at time `t`,
`N(t) = N0 * exp(-(k_N + k_PT) * t)`. -/
def normalPop (p : Params) (N0 t : ℝ) : ℝ :=
  N0 * Real.exp (-(Γ p * t))

/-- Tautomer excited-state population at time `t` for `Γ ≠ k_T`,
`T(t) = N0 * k_PT * (exp(-k_T t) - exp(-Γ t)) / (Γ - k_T)`.  The
definition uses Lean's totalized division; the theorem statements using it
carry the explicit hypothesis `Γ ≠ k_T`. -/
def tautomerPop (p : Params) (N0 t : ℝ) : ℝ :=
  N0 * p.k_PT * (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t))) / (Γ p - p.k_T)

/-- Total tautomer emitted-photon count from the card,
`N_{γ,T} = (k_r / k_T) * N0 * Y_T`, where `k_r` is the tautomer radiative
rate (the card's `k_{T,r}`). -/
def photonCount (p : Params) (N0 k_r : ℝ) : ℝ :=
  (k_r / p.k_T) * N0 * branchYield p

/-- Units and population convention, reusing the kernel convention record. -/
def networkConvention : QuantityConvention where
  symbol := "N(t), T(t); k_N, k_PT, k_T; k_r"
  unit := "dimensionless population; s⁻¹ for rates"
  reference := "irreversible two-state excited-state population network"

/-- Unpacking lemma for the positivity assumptions carried by `Params`. -/
theorem Params.rate_pos (p : Params) : 0 < p.k_N ∧ 0 < p.k_PT ∧ 0 < p.k_T :=
  ⟨p.hN, p.hPT, p.hT⟩

/-- `Γ` is positive for every parameter record. -/
theorem Γ_pos (p : Params) : 0 < Γ p :=
  add_pos p.hN p.hPT

/-- The branch yield is strictly positive. -/
theorem branchYield_pos (p : Params) : 0 < branchYield p :=
  div_pos p.hPT (Γ_pos p)

/-- The branch yield is strictly less than one, because the normal-state loss
channel is present. -/
theorem branchYield_lt_one (p : Params) : branchYield p < 1 := by
  unfold branchYield Γ
  rw [div_lt_one (add_pos p.hN p.hPT)]
  linarith [p.hN]

/-- The branch yield is the normal-loss complement: `1 - Y_T = k_N / Γ`. -/
theorem branchYield_compl (p : Params) :
    1 - branchYield p = p.k_N / Γ p := by
  have hΓ : Γ p ≠ 0 := ne_of_gt (Γ_pos p)
  unfold branchYield
  field_simp [hΓ]
  unfold Γ
  ring

end

end ESIPT

/- ===== Statements.lean ===== -/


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

/- ===== Proofs/Witness.lean ===== -/


/-!
# Concrete witnesses and nontriviality checks (TH-000242)

The witnesses instantiate the hypotheses of the theory card with positive
rate constants.  The principal witness has `k_N = k_PT = k_T = 1`, so
`Γ = 2`, `Y_T = 1/2`, and (with `k_r = 1/2`) the emitted-photon count is
`1/4`.  A second isotopologue with `k_PT = 2` shares `k_N = k_T = 1` and
has `Y_T = 2/3 > 1/2`, showing that the strict isotope comparison is
satisfied.  These checks show that the hypotheses are consistent and that
the main conclusions are not vacuous.
-/

namespace ESIPT

open ChemLean.Kernel Filter MeasureTheory

open scoped Topology

noncomputable section

/-- Principal concrete rate record: `k_N = k_PT = k_T = 1`. -/
def witnessParams : Params where
  k_N := 1
  k_PT := 1
  k_T := 1
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

/-- Heavier-isotopologue concrete rate record: `k_N = 1`, `k_PT = 2`,
`k_T = 1`. -/
def witnessParamsH : Params where
  k_N := 1
  k_PT := 2
  k_T := 1
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

/-- The witness rate record unpacks to positive rates. -/
theorem witness_params_rate_pos :
    0 < witnessParams.k_N ∧ 0 < witnessParams.k_PT ∧ 0 < witnessParams.k_T :=
  Params.rate_pos witnessParams

/-- Numerical branch yield of the principal witness. -/
theorem witness_branchYield : branchYield witnessParams = 1 / 2 := by
  norm_num [branchYield, Γ, witnessParams]

/-- Numerical branch yield of the heavier isotopologue witness. -/
theorem witness_branchYieldH : branchYield witnessParamsH = 2 / 3 := by
  norm_num [branchYield, Γ, witnessParamsH]

/-- Numerical emitted-photon count of the principal witness with
`N0 = 1` and `k_r = 1/2`. -/
theorem witness_photonCount :
    photonCount witnessParams 1 (1 / 2) = 1 / 4 := by
  norm_num [photonCount, branchYield, Γ, witnessParams]

/-- The isotope comparison theorem applied to the two concrete witnesses. -/
theorem witness_isotope_numeric :
    branchYield witnessParams < branchYield witnessParamsH := by
  have h := isotope_branchYield witnessParams witnessParamsH
    (by norm_num [witnessParams, witnessParamsH])
    (by norm_num [witnessParams, witnessParamsH])
    (by norm_num [witnessParams, witnessParamsH])
  simpa [branchYield, Γ, witnessParams, witnessParamsH] using h

/-- The main integrated-yield/photon-count theorem instantiated at the
principal witness, with both sides evaluated to nonzero rational values. -/
theorem witness_main_instance :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        witnessParams.k_PT * normalPop witnessParams 1 t) = 1 / 2 ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 / 2) * tautomerPop witnessParams 1 t) = 1 / 4 := by
  have h := integrated_yield_and_photon_count witnessParams 1
    (by norm_num) (1 / 2) (by norm_num) (by norm_num [witnessParams])
    (by norm_num [Γ, witnessParams])
  constructor
  · have h1 := h.1
    rw [witness_branchYield] at h1
    simpa using h1
  · rw [h.2]
    exact witness_photonCount

/-- The tautomer population at `t = 1` for the principal witness is a
nontrivial positive difference of exponentials. -/
theorem witness_tautomerPop_one :
    tautomerPop witnessParams 1 1 = Real.exp (-1) - Real.exp (-2) := by
  simp [tautomerPop, Γ, witnessParams]
  norm_num

/-- Positivity of the witness tautomer population at `t = 1`. -/
theorem witness_tautomerPop_pos : 0 < tautomerPop witnessParams 1 1 := by
  rw [witness_tautomerPop_one]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))

/-- The population ODE theorem instantiated at the principal witness,
including the two initial conditions. -/
theorem witness_population_ode_instance :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => tautomerPop witnessParams 1 s)
      (witnessParams.k_PT * normalPop witnessParams 1 t -
        witnessParams.k_T * tautomerPop witnessParams 1 t) t) ∧
    normalPop witnessParams 1 0 = 1 ∧
    tautomerPop witnessParams 1 0 = 0 := by
  have h := population_ode witnessParams 1 (by norm_num)
    (by norm_num [Γ, witnessParams])
  exact ⟨h.2.1, by simpa using h.2.2.1, h.2.2.2⟩

/-- The eventual-decay theorem instantiated at the principal witness. -/
theorem witness_eventually_deriv_neg :
    ∀ᶠ t : ℝ in atTop,
      witnessParams.k_PT * normalPop witnessParams 1 t -
        witnessParams.k_T * tautomerPop witnessParams 1 t < 0 :=
  tautomerPop_eventually_deriv_neg witnessParams 1 (by norm_num)
    (by norm_num [Γ, witnessParams])

/-- The formation-then-decay theorem instantiated at the principal witness. -/
theorem witness_formation_then_decay_instance :
    tautomerPop witnessParams 1 0 = 0 ∧
    (∀ t : ℝ, 0 < t → 0 < tautomerPop witnessParams 1 t) ∧
    Tendsto (fun t : ℝ => tautomerPop witnessParams 1 t) atTop (𝓝 0) ∧
    HasDerivAt (fun s : ℝ => tautomerPop witnessParams 1 s)
      (witnessParams.k_PT * 1) 0 ∧
    0 < witnessParams.k_PT * 1 :=
  tautomerPop_formation_then_decay witnessParams 1
    (by norm_num) (by norm_num [Γ, witnessParams])

end

end ESIPT
