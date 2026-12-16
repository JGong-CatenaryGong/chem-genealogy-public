import Definitions
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Twisted intramolecular charge transfer in a constrained two-state network:
statements and proofs (TH-000237)

The main conditional predictions of the theory card are formalized:

* if `D_agg ∩ Θ = ∅`, no torsional path inside `D_agg` reaches `Θ`;
* every torsional path inside `D_agg` is also a path inside `D_sol`, because
  `D_agg ⊆ D_sol`;
* a larger barrier `G(D_agg) > G(D_sol)` implies a smaller CT rate
  `k_CT(D_agg) < k_CT(D_sol)` in the finite-barrier model;
* for positive `k_r`, nonnegative `k_nr`, and positive `k_CT`, the yield
  `Y_LE = k_r / (k_r + k_nr + k_CT)` is strictly decreasing in `k_CT`, so the
  barrier-induced decrease of `k_CT` strictly increases `Y_LE`.

The main theorem `TICT.main_predictions` collects the path-exclusion, rate,
and yield claims; reachability monotonicity is an auxiliary result.  The
caveats of the card (emissive `CT*` and reverse transfer) are recorded as
scope limitations in the report; no unconditional claim is made about them.
-/

namespace TICT

open ChemLean.Kernel

variable {Q : Type*}

noncomputable section

/-! ## Torsional paths and reachability -/

/-- Unpacking lemma for the accessible-domain record: the structure field
`subset` is exported as the theorem `TICT.AccessibleDomains.inclusion`. -/
theorem AccessibleDomains.inclusion (Dom : AccessibleDomains Q) :
    Dom.D_agg ⊆ Dom.D_sol :=
  Dom.subset

/-- The endpoint of a torsional path inside `D` lies in `D`.  This is proved
by induction on the reflexive-transitive closure, so reachability of `Θ` is
genuinely incompatible with `D ∩ Θ = ∅`. -/
theorem pathWithin_end_mem {step : Q → Q → Prop} {D : Set Q} {q q' : Q}
    (hp : PathWithin step D q q') : q' ∈ D := by
  rcases hp with ⟨hq, hp⟩
  induction hp with
  | refl => exact hq
  | tail _ hstep _ => exact hstep.2.2

/-- A path inside a smaller domain is a path inside every larger domain. -/
theorem pathWithin_mono {step : Q → Q → Prop} {D₁ D₂ : Set Q} (hsub : D₁ ⊆ D₂)
    {q q' : Q} (hp : PathWithin step D₁ q q') : PathWithin step D₂ q q' := by
  rcases hp with ⟨hq, hp⟩
  refine ⟨hsub hq, ?_⟩
  have hr : (fun a b => step a b ∧ a ∈ D₁ ∧ b ∈ D₁) ≤
      (fun a b => step a b ∧ a ∈ D₂ ∧ b ∈ D₂) := by
    intro a b h
    exact ⟨h.1, hsub h.2.1, hsub h.2.2⟩
  exact Relation.ReflTransGen.mono hr q q' hp

/-- Reachability of the CT-forming region is monotone in the accessible
domain. -/
theorem reachesCT_mono {step : Q → Q → Prop} {Θ D₁ D₂ : Set Q} (hsub : D₁ ⊆ D₂)
    {q : Q} (h : ReachesCT step Θ D₁ q) : ReachesCT step Θ D₂ q := by
  rcases h with ⟨θ, hθ, hp⟩
  exact ⟨θ, hθ, pathWithin_mono hsub hp⟩

/-- If `D` and `Θ` are disjoint, no torsional path inside `D` reaches the
CT-forming region `Θ`. -/
theorem no_reachesCT_of_disjoint {step : Q → Q → Prop} {Θ D : Set Q}
    (hdisj : D ∩ Θ = ∅) (q : Q) : ¬ ReachesCT step Θ D q := by
  rintro ⟨θ, hθ, hp⟩
  have hmem : θ ∈ D ∩ Θ := ⟨pathWithin_end_mem hp, hθ⟩
  rw [hdisj] at hmem
  exact hmem

/-- The card's path-exclusion statement: `D_agg ∩ Θ = ∅` excludes every
torsional path inside `D_agg` from reaching `Θ`. -/
theorem no_path_to_CT {step : Q → Q → Prop} {Θ D : Set Q}
    (hdisj : D ∩ Θ = ∅) : NoCTPath step Θ D := by
  intro q
  exact no_reachesCT_of_disjoint hdisj q

/-- For the card's accessible domains `D_agg ⊆ D_sol`, any path that reaches
`Θ` inside `D_agg` also reaches `Θ` inside `D_sol`. -/
theorem reachesCT_mono_of_accessible (Dom : AccessibleDomains Q)
    (step : Q → Q → Prop) (Θ : Set Q) {q : Q}
    (h : ReachesCT step Θ Dom.D_agg q) : ReachesCT step Θ Dom.D_sol q :=
  reachesCT_mono Dom.subset h

/-! ## Finite-barrier CT rates -/

/-- The rate from a barrier height is positive for positive `A`, reusing
`ArrheniusInterface.rateConstant_pos` from the shared kernel. -/
theorem kFromBarrier_pos (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T G : ℝ) :
    0 < kFromBarrier C A hA T G :=
  ArrheniusInterface.rateConstant_pos (barrierInterface C A hA G) T

/-- The domain-dependent CT rate is positive. -/
theorem kCT_pos (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) : 0 < kCT C A hA T G D :=
  kFromBarrier_pos C A hA T (G D)

/-- A strictly larger barrier gives a strictly smaller rate when `A > 0`,
`R > 0`, and `T > 0` are shared.  This is the exponential comparison in the
finite-barrier model. -/
theorem kFromBarrier_lt_of_barrier_gt (C : PhysicalConstants) {A T G₁ G₂ : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hG : G₁ < G₂) :
    kFromBarrier C A hA T G₂ < kFromBarrier C A hA T G₁ := by
  unfold kFromBarrier barrierInterface ArrheniusInterface.rateConstant
  have hRT : 0 < C.R * T := mul_pos C.R_pos hT
  have hdiv : G₁ / (C.R * T) < G₂ / (C.R * T) :=
    div_lt_div_of_pos_right hG hRT
  have hneg : -(G₂ / (C.R * T)) < -(G₁ / (C.R * T)) := by linarith
  have hexp : Real.exp (-(G₂ / (C.R * T))) < Real.exp (-(G₁ / (C.R * T))) :=
    Real.exp_lt_exp.mpr hneg
  exact mul_lt_mul_of_pos_left hexp hA

/-- Domain-level form: `G(D_sol) < G(D_agg)` implies
`k_CT(D_agg) < k_CT(D_sol)`. -/
theorem kCT_lt_of_barrier_gt (C : PhysicalConstants) {A T : ℝ} (hA : 0 < A)
    (hT : 0 < T) (G : Set Q → ℝ) {D₁ D₂ : Set Q} (hG : G D₁ < G D₂) :
    kCT C A hA T G D₂ < kCT C A hA T G D₁ :=
  kFromBarrier_lt_of_barrier_gt C hA hT hG

/-! ## LE emission yield -/

/-- The LE emission yield is positive under the card's bounds. -/
theorem emissionYield_pos {k_r k_nr k_CT : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk : 0 < k_CT) : 0 < emissionYield k_r k_nr k_CT := by
  unfold emissionYield
  exact div_pos hkr (by linarith)

/-- The LE emission yield is strictly below one when `k_CT > 0`. -/
theorem emissionYield_lt_one {k_r k_nr k_CT : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk : 0 < k_CT) : emissionYield k_r k_nr k_CT < 1 := by
  unfold emissionYield
  rw [div_lt_one (by linarith)]
  linarith

/-- For fixed `k_r > 0` and `k_nr ≥ 0`, the yield
`Y_LE = k_r / (k_r + k_nr + k_CT)` is strictly decreasing in `k_CT`. -/
theorem emissionYield_strictAnti {k_r k_nr k₁ k₂ : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk₁ : 0 < k₁) (h : k₁ < k₂) :
    emissionYield k_r k_nr k₂ < emissionYield k_r k_nr k₁ := by
  unfold emissionYield
  have hd₁ : 0 < k_r + k_nr + k₁ := by linarith
  have hden : k_r + k_nr + k₁ < k_r + k_nr + k₂ := by linarith
  have hrecip : 1 / (k_r + k_nr + k₂) < 1 / (k_r + k_nr + k₁) :=
    one_div_lt_one_div_of_lt hd₁ hden
  have hmul := mul_lt_mul_of_pos_left hrecip hkr
  simpa [one_div, div_eq_mul_inv] using hmul

/-- The card's emission-enhancement prediction: with shared positive `A`,
`R`, `T`, positive `k_r`, and nonnegative `k_nr`, a larger aggregation barrier
`G(D_sol) < G(D_agg)` yields a larger LE emission yield in `D_agg`. -/
theorem emissionYield_agg_gt_sol (C : PhysicalConstants) {A k_r k_nr T : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (D_agg D_sol : Set Q) (hG : G D_sol < G D_agg) :
    emissionYield k_r k_nr (kCT C A hA T G D_sol) <
      emissionYield k_r k_nr (kCT C A hA T G D_agg) := by
  have hk : kCT C A hA T G D_agg < kCT C A hA T G D_sol :=
    kCT_lt_of_barrier_gt C hA hT G hG
  have hkagg : 0 < kCT C A hA T G D_agg := kCT_pos C A hA T G D_agg
  exact emissionYield_strictAnti hkr hnr hkagg hk

/-! ## Main conditional predictions -/

/-- The constrained two-state network's main conditional predictions: under
the card's accessible-domain setting, path exclusion, shared positive
Arrhenius parameters, dark and irreversibly formed CT state, and a strictly
higher aggregation barrier, (i) no path inside `D_agg` reaches `Θ`,
(ii) the CT rate is smaller in `D_agg`, and (iii) the LE emission yield is
larger in `D_agg`. -/
theorem main_predictions (Dom : AccessibleDomains Q) (step : Q → Q → Prop)
    (Θ : Set Q) (hdisj : Dom.D_agg ∩ Θ = ∅)
    (C : PhysicalConstants) {A k_r k_nr T : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (hG : G Dom.D_sol < G Dom.D_agg) :
    NoCTPath step Θ Dom.D_agg ∧
      kCT C A hA T G Dom.D_agg < kCT C A hA T G Dom.D_sol ∧
      emissionYield k_r k_nr (kCT C A hA T G Dom.D_sol) <
        emissionYield k_r k_nr (kCT C A hA T G Dom.D_agg) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_path_to_CT hdisj
  · exact kCT_lt_of_barrier_gt C hA hT G hG
  · exact emissionYield_agg_gt_sol C hA hT hkr hnr G Dom.D_agg Dom.D_sol hG

end

end TICT
