import Definitions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Statements and proofs for TH-000204: Michaelis–Menten steady-state rate law

The file proves the algebraic QSSA reduction from the complex balance to
`[ES] = e_0 s / (K_M + s)`, the hyperbolic velocity law, its derivative and
half-saturation point, the low- and high-substrate limits, and the relation
between `K_M` and the binding dissociation constant `K_d`.  The main theorem
`MMKIN.michaelisMenten_rateLaw` bundles the card's principal conclusions.
-/

namespace MMKIN

noncomputable section

open Filter
open scoped Topology

/-! ## Dimensions and parameter positivity -/

theorem KM_dimension :
    firstOrderDimension - k1Dimension = ChemLean.Kernel.Dimension.concentration := by
  unfold firstOrderDimension k1Dimension
  decide

theorem Vmax_dimension :
    firstOrderDimension + ChemLean.Kernel.Dimension.concentration = rateDimension := by
  unfold firstOrderDimension rateDimension
  decide

lemma KM_pos {k1 km1 kcat : ℝ} (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) :
    0 < KM k1 km1 kcat := by
  unfold KM
  exact div_pos (add_pos hm1 hc) hk1

lemma Kd_pos {k1 km1 : ℝ} (hk1 : 0 < k1) (hm1 : 0 < km1) : 0 < Kd k1 km1 := by
  unfold Kd
  exact div_pos hm1 hk1

lemma Vmax_pos {kcat e0 : ℝ} (hc : 0 < kcat) (he : 0 < e0) : 0 < Vmax kcat e0 := by
  unfold Vmax
  exact mul_pos hc he

lemma KM_eq_Kd_add (k1 km1 kcat : ℝ) :
    KM k1 km1 kcat = Kd k1 km1 + kcat / k1 := by
  unfold KM Kd
  ring

lemma KM_eq_Kd_mul {k1 km1 kcat : ℝ} (hk1 : 0 < k1) (hm1 : 0 < km1) :
    KM k1 km1 kcat = Kd k1 km1 * (1 + kcat / km1) := by
  unfold KM Kd
  field_simp [ne_of_gt hk1, ne_of_gt hm1]

lemma Kd_lt_KM {k1 km1 kcat : ℝ} (hk1 : 0 < k1) (hc : 0 < kcat) :
    Kd k1 km1 < KM k1 km1 kcat := by
  rw [KM_eq_Kd_add]
  have hpos : 0 < kcat / k1 := div_pos hc hk1
  linarith

lemma KM_eq_Kd_iff {k1 km1 kcat : ℝ} (hk1 : 0 < k1) :
    KM k1 km1 kcat = Kd k1 km1 ↔ kcat = 0 := by
  constructor
  · intro h
    have h' : kcat / k1 = 0 := by
      have h'' : Kd k1 km1 + kcat / k1 = Kd k1 km1 := by
        rw [← KM_eq_Kd_add]
        exact h
      linarith
    exact (div_eq_zero_iff.mp h').resolve_right (ne_of_gt hk1)
  · intro h
    rw [h]
    unfold KM Kd
    ring

lemma KM_tendsto_Kd {k1 km1 : ℝ} :
    Tendsto (fun t : ℝ => KM k1 km1 t) (𝓝 0) (𝓝 (Kd k1 km1)) := by
  have h : Tendsto (fun t : ℝ => (km1 + t) / k1) (𝓝 0) (𝓝 (km1 / k1)) := by
    have h1 : Tendsto (fun t : ℝ => km1 + t) (𝓝 0) (𝓝 km1) := by
      simpa using (tendsto_const_nhds (x := km1)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact h1.div_const k1
  simpa [KM, Kd] using h

/-! ## QSSA reduction -/

lemma qssa_balance {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (hs : 0 ≤ s) :
    complexNetRate k1 km1 kcat e0 s (complexConcentration k1 km1 kcat e0 s) = 0 := by
  have hKM : 0 < KM k1 km1 kcat := KM_pos hk1 hm1 hc
  have hden : 0 < KM k1 km1 kcat + s := add_pos_of_pos_of_nonneg hKM hs
  unfold complexNetRate complexConcentration KM
  field_simp [ne_of_gt hk1, ne_of_gt hden]
  ring

lemma qssa_unique {k1 km1 kcat e0 s x : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (hs : 0 ≤ s)
    (hbal : complexNetRate k1 km1 kcat e0 s x = 0) :
    x = complexConcentration k1 km1 kcat e0 s := by
  have hKM : 0 < KM k1 km1 kcat := KM_pos hk1 hm1 hc
  have hden : 0 < KM k1 km1 kcat + s := add_pos_of_pos_of_nonneg hKM hs
  have hDpos : 0 < k1 * s + (km1 + kcat) := by
    have h1 : 0 ≤ k1 * s := mul_nonneg (le_of_lt hk1) hs
    have h2 : 0 < km1 + kcat := add_pos hm1 hc
    linarith
  have hD : k1 * s + (km1 + kcat) ≠ 0 := ne_of_gt hDpos
  have hx : (k1 * s + (km1 + kcat)) * x = k1 * e0 * s := by
    unfold complexNetRate at hbal
    linear_combination -hbal
  unfold complexConcentration KM
  calc x = (k1 * e0 * s) / (k1 * s + (km1 + kcat)) := by
        rw [eq_div_iff hD]
        linear_combination hx
    _ = e0 * s / ((km1 + kcat) / k1 + s) := by
        field_simp [ne_of_gt hk1]
        ring

lemma complexConcentration_pos {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 < e0) (hs : 0 < s) :
    0 < complexConcentration k1 km1 kcat e0 s := by
  unfold complexConcentration
  have hKM := KM_pos hk1 hm1 hc
  exact div_pos (mul_pos he hs) (add_pos hKM hs)

lemma complexConcentration_nonneg {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 ≤ e0) (hs : 0 ≤ s) :
    0 ≤ complexConcentration k1 km1 kcat e0 s := by
  unfold complexConcentration
  have hKM := KM_pos hk1 hm1 hc
  exact div_nonneg (mul_nonneg he hs) (le_of_lt (add_pos_of_pos_of_nonneg hKM hs))

lemma complexConcentration_le_total {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 ≤ e0) (hs : 0 ≤ s) :
    complexConcentration k1 km1 kcat e0 s ≤ e0 := by
  unfold complexConcentration
  have hKM := KM_pos hk1 hm1 hc
  have hden : 0 < KM k1 km1 kcat + s := add_pos_of_pos_of_nonneg hKM hs
  rw [div_le_iff₀ hden]
  have h : 0 ≤ e0 * KM k1 km1 kcat := mul_nonneg he (le_of_lt hKM)
  nlinarith

lemma complexConcentration_lt_total {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 < e0) (hs : 0 < s) :
    complexConcentration k1 km1 kcat e0 s < e0 := by
  unfold complexConcentration
  have hKM := KM_pos hk1 hm1 hc
  have hden : 0 < KM k1 km1 kcat + s := add_pos hKM hs
  rw [div_lt_iff₀ hden]
  have h : 0 < e0 * KM k1 km1 kcat := mul_pos he hKM
  nlinarith

lemma freeEnzyme_eq (k1 km1 kcat e0 s : ℝ) :
    freeEnzyme k1 km1 kcat e0 s = e0 - complexConcentration k1 km1 kcat e0 s := rfl

lemma freeEnzyme_add_complex (k1 km1 kcat e0 s : ℝ) :
    freeEnzyme k1 km1 kcat e0 s + complexConcentration k1 km1 kcat e0 s = e0 := by
  unfold freeEnzyme
  ring

lemma freeEnzyme_nonneg {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 ≤ e0) (hs : 0 ≤ s) :
    0 ≤ freeEnzyme k1 km1 kcat e0 s := by
  unfold freeEnzyme
  linarith [complexConcentration_le_total (k1 := k1) (km1 := km1) (kcat := kcat)
    (e0 := e0) (s := s) hk1 hm1 hc he hs]

lemma freeEnzyme_pos {k1 km1 kcat e0 s : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he : 0 < e0) (hs : 0 < s) :
    0 < freeEnzyme k1 km1 kcat e0 s := by
  unfold freeEnzyme
  linarith [complexConcentration_lt_total (k1 := k1) (km1 := km1) (kcat := kcat)
    (e0 := e0) (s := s) hk1 hm1 hc he hs]

lemma complexConcentration_balance_iff {k1 km1 kcat e0 s x : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (hs : 0 ≤ s) :
    complexNetRate k1 km1 kcat e0 s x = 0 ↔
      x = complexConcentration k1 km1 kcat e0 s := by
  constructor
  · exact qssa_unique hk1 hm1 hc hs
  · intro h
    rw [h]
    exact qssa_balance hk1 hm1 hc hs

/-! ## Kernel interface checks -/

lemma rateLaw_apply (k1 km1 kcat e0 s : ℝ) :
    (rateLaw k1 km1 kcat e0).rate s = mechanismRate k1 km1 kcat e0 s := rfl

lemma complexSteady_rate (k1 km1 kcat e0 s x : ℝ)
    (h : complexNetRate k1 km1 kcat e0 s x = 0) :
    (complexSteady k1 km1 kcat e0 s x h).intermediateRate 0 = 0 :=
  (complexSteady k1 km1 kcat e0 s x h).isSteady 0

lemma mechanismRate_eq (k1 km1 kcat e0 s : ℝ) :
    kcat * complexConcentration k1 km1 kcat e0 s =
      mechanismRate k1 km1 kcat e0 s := by
  unfold mechanismRate mmRate complexConcentration Vmax
  ring

lemma qssa_rateLaw {k1 km1 kcat e0 s x : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (hs : 0 ≤ s)
    (hbal : complexNetRate k1 km1 kcat e0 s x = 0) :
    kcat * x = mechanismRate k1 km1 kcat e0 s := by
  rw [qssa_unique hk1 hm1 hc hs hbal]
  exact mechanismRate_eq k1 km1 kcat e0 s

/-! ## Calculus of the hyperbolic law -/

lemma mmRate_hasDerivAt (KM Vmax s : ℝ) (hden : KM + s ≠ 0) :
    HasDerivAt (fun u : ℝ => mmRate KM Vmax u)
      (Vmax * KM / (KM + s) ^ 2) s := by
  unfold mmRate
  have hnum : HasDerivAt (fun u : ℝ => Vmax * u) Vmax s :=
    hasDerivAt_const_mul (x := s) Vmax
  have hden' : HasDerivAt (fun u : ℝ => KM + u) 1 s :=
    (hasDerivAt_id' s).const_add KM
  have hdiv := hnum.div hden' hden
  convert hdiv using 1
  field_simp [hden]
  ring

lemma mmRate_deriv_pos {KM Vmax : ℝ} (hKM : 0 < KM) (hV : 0 < Vmax)
    {s : ℝ} (hs : 0 ≤ s) :
    0 < Vmax * KM / (KM + s) ^ 2 := by
  have hden : 0 < KM + s := add_pos_of_pos_of_nonneg hKM hs
  exact div_pos (mul_pos hV hKM) (pow_pos hden 2)

lemma mmRate_deriv_hasDerivAt_pos {KM Vmax : ℝ} (hKM : 0 < KM) (hV : 0 < Vmax)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun u : ℝ => mmRate KM Vmax u)
        (Vmax * KM / (KM + s) ^ 2) s ∧
      0 < Vmax * KM / (KM + s) ^ 2 := by
  have hden : KM + s ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hKM hs)
  exact ⟨mmRate_hasDerivAt KM Vmax s hden, mmRate_deriv_pos hKM hV hs⟩

lemma mmRate_eq_const_sub {KM Vmax s : ℝ} (hden : KM + s ≠ 0) :
    mmRate KM Vmax s = Vmax - Vmax * KM / (KM + s) := by
  unfold mmRate
  field_simp [hden]
  ring

lemma mmRate_div_eq {KM Vmax s : ℝ} (hden : KM + s ≠ 0) (hs : s ≠ 0) :
    mmRate KM Vmax s / s = Vmax / (KM + s) := by
  unfold mmRate
  field_simp [hden, hs]

lemma mmRate_half {KM Vmax : ℝ} (hKM : 0 < KM) :
    mmRate KM Vmax KM = Vmax / 2 := by
  have hden : KM + KM ≠ 0 := by positivity
  unfold mmRate
  field_simp [hden]
  ring

lemma mmRate_strictMonoOn {KM Vmax : ℝ} (hKM : 0 < KM) (hV : 0 < Vmax) :
    StrictMonoOn (fun s : ℝ => mmRate KM Vmax s) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := le_of_lt (lt_of_le_of_lt ha0 hab)
  have hda : 0 < KM + a := add_pos_of_pos_of_nonneg hKM ha0
  have hdb : 0 < KM + b := add_pos_of_pos_of_nonneg hKM hb0
  have hdiff : mmRate KM Vmax b - mmRate KM Vmax a =
      Vmax * KM * (b - a) / ((KM + b) * (KM + a)) := by
    unfold mmRate
    field_simp [ne_of_gt hda, ne_of_gt hdb]
    ring
  have hpos : 0 < Vmax * KM * (b - a) / ((KM + b) * (KM + a)) := by
    have h1 : 0 < Vmax * KM := mul_pos hV hKM
    have h2 : 0 < b - a := sub_pos.mpr hab
    have h3 : 0 < (KM + b) * (KM + a) := mul_pos hdb hda
    exact div_pos (mul_pos h1 h2) h3
  have hlt : mmRate KM Vmax a < mmRate KM Vmax b := by
    linarith
  exact hlt

lemma mmRate_nonneg {KM Vmax s : ℝ} (hKM : 0 < KM) (hV : 0 < Vmax) (hs : 0 ≤ s) :
    0 ≤ mmRate KM Vmax s := by
  have hden : 0 < KM + s := add_pos_of_pos_of_nonneg hKM hs
  unfold mmRate
  exact div_nonneg (mul_nonneg (le_of_lt hV) hs) (le_of_lt hden)

lemma mmRate_lt_Vmax {KM Vmax s : ℝ} (hKM : 0 < KM) (hV : 0 < Vmax) (hs : 0 ≤ s) :
    mmRate KM Vmax s < Vmax := by
  have hden : 0 < KM + s := add_pos_of_pos_of_nonneg hKM hs
  unfold mmRate
  rw [div_lt_iff₀ hden]
  have h : 0 < Vmax * KM := mul_pos hV hKM
  nlinarith

lemma mmRate_ratio_tendsto_zero {KM Vmax : ℝ} (hKM : 0 < KM) :
    Tendsto (fun s : ℝ => mmRate KM Vmax s / s) (𝓝[>] 0) (𝓝 (Vmax / KM)) := by
  have hdenlim : Tendsto (fun s : ℝ => KM + s) (𝓝 0) (𝓝 KM) := by
    simpa using (tendsto_const_nhds (x := KM)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hcont : Tendsto (fun s : ℝ => Vmax / (KM + s)) (𝓝 0) (𝓝 (Vmax / KM)) :=
    (tendsto_const_nhds (x := Vmax)).div hdenlim (ne_of_gt hKM)
  have hcont' : Tendsto (fun s : ℝ => Vmax / (KM + s)) (𝓝[>] 0) (𝓝 (Vmax / KM)) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine hcont'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with s hs
  have hs0 : 0 < s := hs
  have hden : KM + s ≠ 0 := ne_of_gt (add_pos hKM hs0)
  exact (mmRate_div_eq hden (ne_of_gt hs0)).symm

lemma mmRate_tendsto_atTop {KM Vmax : ℝ} :
    Tendsto (fun s : ℝ => mmRate KM Vmax s) atTop (𝓝 Vmax) := by
  have hev : ∀ᶠ s : ℝ in atTop, KM + s ≠ 0 := by
    have hge : ∀ᶠ s : ℝ in atTop, -KM + 1 ≤ s := eventually_ge_atTop (-KM + 1)
    filter_upwards [hge] with s hs
    linarith
  have hzero : Tendsto (fun s : ℝ => Vmax * KM / (KM + s)) atTop (𝓝 0) := by
    have hden : Tendsto (fun s : ℝ => KM + s) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b - KM, ?_⟩
      intro a ha
      linarith
    exact (tendsto_const_nhds (x := Vmax * KM)).div_atTop hden
  have hlim : Tendsto (fun s : ℝ => Vmax - Vmax * KM / (KM + s)) atTop (𝓝 (Vmax - 0)) :=
    tendsto_const_nhds.sub hzero
  have hlim' : Tendsto (fun s : ℝ => Vmax - Vmax * KM / (KM + s)) atTop (𝓝 Vmax) := by
    simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards [hev] with s hs
  exact (mmRate_eq_const_sub hs).symm

lemma velocity_tendsto_atTop {k1 km1 kcat e0 : ℝ} :
    Tendsto (fun s : ℝ => mechanismRate k1 km1 kcat e0 s) atTop
      (𝓝 (Vmax kcat e0)) := by
  exact mmRate_tendsto_atTop (KM := KM k1 km1 kcat) (Vmax := Vmax kcat e0)

lemma velocity_ratio_tendsto_zero {k1 km1 kcat e0 : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) :
    Tendsto (fun s : ℝ => mechanismRate k1 km1 kcat e0 s / s) (𝓝[>] 0)
      (𝓝 (Vmax kcat e0 / KM k1 km1 kcat)) := by
  simpa [mechanismRate] using
    mmRate_ratio_tendsto_zero (KM := KM k1 km1 kcat) (Vmax := Vmax kcat e0)
      (KM_pos hk1 hm1 hc)

/-! ## Main bundled theorem -/

/-- **Main theorem.** Under positive rate constants, positive total enzyme and
nonnegative substrate, the exact QSSA complex balance forces the complex
concentration `[ES] = e_0 s / (K_M + s)`, the velocity `v = k_cat [ES] =
V_max s / (K_M + s)`, strict positivity of `dv/ds`, the half-saturation value
`v(K_M) = V_max / 2`, the low-substrate linear asymptotics, the saturation
limit `v → V_max`, and the relation `K_M = K_d + k_cat / k_1 > K_d`. -/
theorem michaelisMenten_rateLaw
    {k1 km1 kcat e0 s x : ℝ}
    (hk1 : 0 < k1) (hm1 : 0 < km1) (hc : 0 < kcat) (he0 : 0 < e0)
    (hs : 0 ≤ s)
    (hbal : complexNetRate k1 km1 kcat e0 s x = 0) :
    x = complexConcentration k1 km1 kcat e0 s ∧
    kcat * x = mechanismRate k1 km1 kcat e0 s ∧
    0 ≤ x ∧ x ≤ e0 ∧
    0 ≤ freeEnzyme k1 km1 kcat e0 s ∧
    HasDerivAt (fun u : ℝ => mechanismRate k1 km1 kcat e0 u)
      (Vmax kcat e0 * KM k1 km1 kcat / (KM k1 km1 kcat + s) ^ 2) s ∧
    0 < Vmax kcat e0 * KM k1 km1 kcat / (KM k1 km1 kcat + s) ^ 2 ∧
    mechanismRate k1 km1 kcat e0 (KM k1 km1 kcat) = Vmax kcat e0 / 2 ∧
    Tendsto (fun u : ℝ => mechanismRate k1 km1 kcat e0 u / u) (𝓝[>] 0)
      (𝓝 (Vmax kcat e0 / KM k1 km1 kcat)) ∧
    Tendsto (fun u : ℝ => mechanismRate k1 km1 kcat e0 u) atTop
      (𝓝 (Vmax kcat e0)) ∧
    KM k1 km1 kcat = Kd k1 km1 + kcat / k1 ∧
    Kd k1 km1 < KM k1 km1 kcat := by
  have hKM : 0 < KM k1 km1 kcat := KM_pos hk1 hm1 hc
  have hV : 0 < Vmax kcat e0 := Vmax_pos hc he0
  have hx : x = complexConcentration k1 km1 kcat e0 s :=
    qssa_unique hk1 hm1 hc hs hbal
  have hxnonneg : 0 ≤ x := by
    rw [hx]
    exact complexConcentration_nonneg hk1 hm1 hc (le_of_lt he0) hs
  have hxle : x ≤ e0 := by
    rw [hx]
    exact complexConcentration_le_total hk1 hm1 hc (le_of_lt he0) hs
  have hfree : 0 ≤ freeEnzyme k1 km1 kcat e0 s :=
    freeEnzyme_nonneg hk1 hm1 hc (le_of_lt he0) hs
  have hrate : kcat * x = mechanismRate k1 km1 kcat e0 s :=
    qssa_rateLaw hk1 hm1 hc hs hbal
  have hderiv : HasDerivAt (fun u : ℝ => mechanismRate k1 km1 kcat e0 u)
      (Vmax kcat e0 * KM k1 km1 kcat / (KM k1 km1 kcat + s) ^ 2) s := by
    simpa [mechanismRate] using
      mmRate_hasDerivAt (KM := KM k1 km1 kcat) (Vmax := Vmax kcat e0) s
        (ne_of_gt (add_pos_of_pos_of_nonneg hKM hs))
  have hderivpos : 0 < Vmax kcat e0 * KM k1 km1 kcat /
      (KM k1 km1 kcat + s) ^ 2 :=
    mmRate_deriv_pos hKM hV hs
  have hhalf : mechanismRate k1 km1 kcat e0 (KM k1 km1 kcat) = Vmax kcat e0 / 2 := by
    simpa [mechanismRate] using
      (mmRate_half (KM := KM k1 km1 kcat) (Vmax := Vmax kcat e0) hKM)
  have hratio := velocity_ratio_tendsto_zero (e0 := e0) hk1 hm1 hc
  have hatTop := velocity_tendsto_atTop (k1 := k1) (km1 := km1) (kcat := kcat)
    (e0 := e0)
  have hKadd := KM_eq_Kd_add k1 km1 kcat
  have hKlt : Kd k1 km1 < KM k1 km1 kcat := Kd_lt_KM hk1 hc
  exact ⟨hx, hrate, hxnonneg, hxle, hfree, hderiv, hderivpos, hhalf,
    hratio, hatTop, hKadd, hKlt⟩

end

end MMKIN
