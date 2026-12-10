import Proofs.Basic
import Statements

/-!
# Long-time and secular limits for the parent–daughter chain

The transient long-time limit and the secular `λ₂ → ∞` regime are proved here.  Every
theorem keeps the card's hypotheses explicit: `0 < lam₁`, `lam₁ < lam₂` (transient) or
`lam₂ → ∞` at fixed `t > 0` (secular), and `N₁(0) ≠ 0` when the ratio is formed.
-/

namespace EQChain

open Filter Topology

/-! ### Transient long-time limit of `N₂/N₁` -/

theorem numberRatio_tendsto_limit {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁)
    (h21 : lam₁ < lam₂) : NumberRatioLimitStatement N₁₀ lam₁ lam₂ := by
  have hd : 0 < lam₂ - lam₁ := by linarith
  have hne : lam₂ - lam₁ ≠ 0 := ne_of_gt hd
  unfold NumberRatioLimitStatement
  have hfun : (fun t : ℝ => numberRatio N₁₀ lam₁ lam₂ t)
      = fun t : ℝ => (lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
    funext t
    exact numberRatio_eq hN hne t
  rw [hfun, transientNumberRatioLimit]
  simpa using (tendsto_one_sub_exp hd).const_mul (lam₁ / (lam₂ - lam₁))

/-! ### Transient long-time limit of `A₂/A₁` -/

theorem activityRatio_tendsto_limit {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁)
    (h21 : lam₁ < lam₂) : ActivityRatioLimitStatement N₁₀ lam₁ lam₂ := by
  have hd : 0 < lam₂ - lam₁ := by linarith
  have hne : lam₂ - lam₁ ≠ 0 := ne_of_gt hd
  have h1ne : lam₁ ≠ 0 := ne_of_gt h1
  unfold ActivityRatioLimitStatement
  have hfun : (fun t : ℝ => activityRatio N₁₀ lam₁ lam₂ t)
      = fun t : ℝ => (lam₂ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
    funext t
    exact activityRatio_eq hN h1ne hne t
  rw [hfun, transientActivityRatioLimit]
  simpa using (tendsto_one_sub_exp hd).const_mul (lam₂ / (lam₂ - lam₁))

/-! ### Additional initial daughter terms -/

theorem seededNumberRatio_tendsto_limit {N₁₀ N₂₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁)
    (h21 : lam₁ < lam₂) : SeededNumberRatioStatement N₁₀ N₂₀ lam₁ lam₂ := by
  have hd : 0 < lam₂ - lam₁ := by linarith
  have h2 : 0 < lam₂ := by linarith
  have hne : lam₂ - lam₁ ≠ 0 := ne_of_gt hd
  unfold SeededNumberRatioStatement
  constructor
  · have hfun : (fun t : ℝ => seededNumberRatio N₁₀ N₂₀ lam₁ lam₂ t)
        = fun t : ℝ =>
            (lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t)))
              + (N₂₀ / N₁₀) * Real.exp (-((lam₂ - lam₁) * t)) := by
      funext t
      exact seededNumberRatio_eq hN hne t
    rw [hfun, transientNumberRatioLimit]
    have hA : Tendsto
        (fun t : ℝ => (lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))))
        atTop (nhds (lam₁ / (lam₂ - lam₁))) := by
      simpa using (tendsto_one_sub_exp hd).const_mul (lam₁ / (lam₂ - lam₁))
    have hB : Tendsto (fun t : ℝ => (N₂₀ / N₁₀) * Real.exp (-((lam₂ - lam₁) * t)))
        atTop (nhds 0) := by
      simpa using (tendsto_exp_decay hd).const_mul (N₂₀ / N₁₀)
    simpa using hA.add hB
  · simpa using (tendsto_exp_decay h2).const_mul N₂₀

/-! ### Not exact at finite time -/

theorem finite_time_below_limit {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁)
    (h21 : lam₁ < lam₂) : FiniteTimeNonEquilibriumStatement N₁₀ lam₁ lam₂ := by
  have hd : 0 < lam₂ - lam₁ := by linarith
  have hne : lam₂ - lam₁ ≠ 0 := ne_of_gt hd
  unfold FiniteTimeNonEquilibriumStatement
  constructor
  · intro t ht
    rw [numberRatio_eq hN hne t, transientNumberRatioLimit]
    have hc : 0 < lam₁ / (lam₂ - lam₁) := div_pos h1 hd
    have hexp_lt : Real.exp (-((lam₂ - lam₁) * t)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [mul_pos hd ht]
    have hexp_pos : 0 < Real.exp (-((lam₂ - lam₁) * t)) := Real.exp_pos _
    have hlt : 1 - Real.exp (-((lam₂ - lam₁) * t)) < 1 := by linarith
    calc lam₁ / (lam₂ - lam₁) * (1 - Real.exp (-((lam₂ - lam₁) * t)))
        < lam₁ / (lam₂ - lam₁) * 1 := mul_lt_mul_of_pos_left hlt hc
      _ = lam₁ / (lam₂ - lam₁) := mul_one _
  · exact numberRatio_zero N₁₀ lam₁ lam₂

/-! ### The inverted regime `λ₂ < λ₁` -/

theorem numberRatio_tendsto_atTop_of_lt {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h2 : 0 < lam₂)
    (h12 : lam₂ < lam₁) : InvertedRegimeStatement N₁₀ lam₁ lam₂ := by
  have h1 : 0 < lam₁ := lt_trans h2 h12
  have hd : lam₂ - lam₁ < 0 := by linarith
  have hne : lam₂ - lam₁ ≠ 0 := ne_of_lt hd
  have hδ : 0 < lam₁ - lam₂ := by linarith
  unfold InvertedRegimeStatement
  have hfun : (fun t : ℝ => numberRatio N₁₀ lam₁ lam₂ t)
      = fun t : ℝ => (lam₁ / (lam₁ - lam₂)) * (Real.exp ((lam₁ - lam₂) * t) - 1) := by
    funext t
    rw [numberRatio_eq hN hne t]
    have harg : -((lam₂ - lam₁) * t) = (lam₁ - lam₂) * t := by ring
    have hcoe : lam₁ / (lam₂ - lam₁) = -(lam₁ / (lam₁ - lam₂)) := by
      field_simp
      ring
    rw [harg, hcoe]
    ring
  rw [hfun]
  have hexp : Tendsto (fun t : ℝ => Real.exp ((lam₁ - lam₂) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hδ tendsto_id)
  have hsub : Tendsto (fun t : ℝ => Real.exp ((lam₁ - lam₂) * t) - 1) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-1) hexp
    simpa [sub_eq_add_neg] using h
  exact Tendsto.const_mul_atTop (div_pos h1 hδ) hsub

/-! ### Secular regime `λ₂ → ∞` at fixed positive time -/

/-- The activity ratio tends to `1`: `A₂ ≈ A₁`. -/
theorem secular_activityRatio_tendsto_one {N₁₀ lam₁ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁)
    {t : ℝ} (ht : 0 < t) : SecularActivityRatioStatement N₁₀ lam₁ t := by
  unfold SecularActivityRatioStatement
  have hEq : (fun lam₂ : ℝ => activityRatio N₁₀ lam₁ lam₂ t) =ᶠ[atTop]
      (fun lam₂ : ℝ => (1 + lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t)))) := by
    filter_upwards [eventually_gt_atTop lam₁] with lam₂ hx
    have hne : lam₂ - lam₁ ≠ 0 := by linarith
    rw [activityRatio_eq hN (ne_of_gt h1) hne t]
    have hcoe : lam₂ / (lam₂ - lam₁) = 1 + lam₁ / (lam₂ - lam₁) := by
      field_simp
      ring
    rw [hcoe]
  have hlim : Tendsto
      (fun lam₂ : ℝ => (1 + lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))))
      atTop (nhds ((1 + 0) * (1 - 0))) := by
    refine Tendsto.mul ?_ ?_
    · simpa using tendsto_const_nhds.add (tendsto_div_sub_atTop lam₁)
    · simpa using tendsto_const_nhds.sub (tendsto_exp_decay_shift lam₁ t ht)
  have hval : (1 + 0) * (1 - 0) = (1 : ℝ) := by norm_num
  rw [hval] at hlim
  exact Tendsto.congr' hEq.symm hlim

/-- In the secular limit the daughter activity is carried onto the parent activity, so both
decay with the parent's factor `e^{-λ₁t}`. -/
theorem secular_activity_tendsto {N₁₀ lam₁ : ℝ} (h1 : 0 < lam₁) {t : ℝ} (ht : 0 < t) :
    SecularActivityStatement N₁₀ lam₁ t := by
  unfold SecularActivityStatement
  have hEq : (fun lam₂ : ℝ => daughterActivity N₁₀ lam₁ lam₂ t) =ᶠ[atTop]
      (fun lam₂ : ℝ =>
        (1 + lam₁ / (lam₂ - lam₁))
          * (lam₁ * N₁₀ * Real.exp (-(lam₁ * t)) - lam₁ * N₁₀ * Real.exp (-(lam₂ * t)))) := by
    filter_upwards [eventually_gt_atTop lam₁] with lam₂ hx
    have hne : lam₂ - lam₁ ≠ 0 := by linarith
    rw [daughterActivity_def, daughterNumber_def]
    field_simp
    ring
  have hlim : Tendsto
      (fun lam₂ : ℝ =>
        (1 + lam₁ / (lam₂ - lam₁))
          * (lam₁ * N₁₀ * Real.exp (-(lam₁ * t)) - lam₁ * N₁₀ * Real.exp (-(lam₂ * t))))
      atTop (nhds ((1 + 0) * (lam₁ * N₁₀ * Real.exp (-(lam₁ * t)) - lam₁ * N₁₀ * 0))) := by
    refine Tendsto.mul ?_ ?_
    · simpa using tendsto_const_nhds.add (tendsto_div_sub_atTop lam₁)
    · refine tendsto_const_nhds.sub ?_
      simpa using (tendsto_exp_decay_atTop ht).const_mul (lam₁ * N₁₀)
  have hval : (1 + 0) * (lam₁ * N₁₀ * Real.exp (-(lam₁ * t)) - lam₁ * N₁₀ * 0)
      = parentActivity N₁₀ lam₁ t := by
    rw [parentActivity_def, parentNumber_def]
    ring
  rw [hval] at hlim
  exact Tendsto.congr' hEq.symm hlim

/-- The secular surrogate: `N₂/((λ₁/λ₂)N₁) → 1`, i.e. `N₂ ≈ (λ₁/λ₂)N₁`. -/
theorem secular_number_tendsto_one {N₁₀ lam₁ : ℝ} (hN : N₁₀ ≠ 0) (h1 : 0 < lam₁) {t : ℝ}
    (ht : 0 < t) : SecularNumberStatement N₁₀ lam₁ t := by
  unfold SecularNumberStatement
  have hEq :
      (fun lam₂ : ℝ =>
          daughterNumber N₁₀ lam₁ lam₂ t / (secularNumberSurrogate lam₁ lam₂ * parentNumber N₁₀ lam₁ t))
        =ᶠ[atTop]
      (fun lam₂ : ℝ => (1 + lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t)))) := by
    filter_upwards [eventually_gt_atTop lam₁] with lam₂ hx
    have hne : lam₂ - lam₁ ≠ 0 := by linarith
    have hx0 : lam₂ ≠ 0 := by linarith
    have he1 : Real.exp (-(lam₁ * t)) ≠ 0 := Real.exp_ne_zero _
    rw [secularNumberSurrogate, daughterNumber_eq_factor hne t, parentNumber_def]
    field_simp
    ring
  have hlim : Tendsto
      (fun lam₂ : ℝ => (1 + lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))))
      atTop (nhds ((1 + 0) * (1 - 0))) := by
    refine Tendsto.mul ?_ ?_
    · simpa using tendsto_const_nhds.add (tendsto_div_sub_atTop lam₁)
    · simpa using tendsto_const_nhds.sub (tendsto_exp_decay_shift lam₁ t ht)
  have hval : (1 + 0) * (1 - 0) = (1 : ℝ) := by norm_num
  rw [hval] at hlim
  exact Tendsto.congr' hEq.symm hlim

/-! ### Asymptotic balance of production and loss -/

theorem rate_balance_tendsto_zero {N₁₀ lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (h21 : lam₁ < lam₂) :
    Tendsto (fun t : ℝ => lam₁ * parentNumber N₁₀ lam₁ t - lam₂ * daughterNumber N₁₀ lam₁ lam₂ t)
      atTop (nhds 0) := by
  have hne : lam₂ - lam₁ ≠ 0 := by linarith
  have hfun : (fun t : ℝ => lam₁ * parentNumber N₁₀ lam₁ t - lam₂ * daughterNumber N₁₀ lam₁ lam₂ t)
      = fun t : ℝ =>
          (-(lam₁ * lam₁ * N₁₀) / (lam₂ - lam₁)) * Real.exp (-(lam₁ * t))
            + (lam₂ * lam₁ * N₁₀ / (lam₂ - lam₁)) * Real.exp (-(lam₂ * t)) := by
    funext t
    exact rate_balance_eq hne t
  rw [hfun]
  have hA : Tendsto (fun t : ℝ => (-(lam₁ * lam₁ * N₁₀) / (lam₂ - lam₁)) * Real.exp (-(lam₁ * t)))
      atTop (nhds 0) := by
    simpa using (tendsto_exp_decay h1).const_mul (-(lam₁ * lam₁ * N₁₀) / (lam₂ - lam₁))
  have hB : Tendsto (fun t : ℝ => (lam₂ * lam₁ * N₁₀ / (lam₂ - lam₁)) * Real.exp (-(lam₂ * t)))
      atTop (nhds 0) := by
    simpa using (tendsto_exp_decay h2).const_mul (lam₂ * lam₁ * N₁₀ / (lam₂ - lam₁))
  simpa using hA.add hB

end EQChain
