import Definitions

/-!
# Algebraic and asymptotic lemmas for the parent–daughter chain

All identities below are purely algebraic consequences of the closed forms fixed in
`Definitions.lean`; the only analytic input is `Real.exp` decay at `±∞`.
-/

namespace EQChain

open Filter Topology

/-! ### Unfolding lemmas for the model objects -/

@[simp] theorem parentNumber_def (N₁₀ lam₁ : ℝ) (t : ℝ) :
    parentNumber N₁₀ lam₁ t = N₁₀ * Real.exp (-(lam₁ * t)) := rfl

@[simp] theorem daughterNumber_def (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    daughterNumber N₁₀ lam₁ lam₂ t
      = lam₁ * N₁₀ * (Real.exp (-(lam₁ * t)) - Real.exp (-(lam₂ * t))) / (lam₂ - lam₁) := rfl

@[simp] theorem seededDaughterNumber_def (N₁₀ N₂₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    seededDaughterNumber N₁₀ N₂₀ lam₁ lam₂ t
      = daughterNumber N₁₀ lam₁ lam₂ t + N₂₀ * Real.exp (-(lam₂ * t)) := rfl

@[simp] theorem parentActivity_def (N₁₀ lam₁ : ℝ) (t : ℝ) :
    parentActivity N₁₀ lam₁ t = lam₁ * parentNumber N₁₀ lam₁ t := rfl

@[simp] theorem daughterActivity_def (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    daughterActivity N₁₀ lam₁ lam₂ t = lam₂ * daughterNumber N₁₀ lam₁ lam₂ t := rfl

@[simp] theorem numberRatio_def (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    numberRatio N₁₀ lam₁ lam₂ t = daughterNumber N₁₀ lam₁ lam₂ t / parentNumber N₁₀ lam₁ t := rfl

@[simp] theorem seededNumberRatio_def (N₁₀ N₂₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    seededNumberRatio N₁₀ N₂₀ lam₁ lam₂ t
      = seededDaughterNumber N₁₀ N₂₀ lam₁ lam₂ t / parentNumber N₁₀ lam₁ t := rfl

@[simp] theorem activityRatio_def (N₁₀ lam₁ lam₂ : ℝ) (t : ℝ) :
    activityRatio N₁₀ lam₁ lam₂ t
      = daughterActivity N₁₀ lam₁ lam₂ t / parentActivity N₁₀ lam₁ t := rfl

/-! ### Positivity and non-vanishing of the parent number -/

theorem parentNumber_pos (N₁₀ lam₁ : ℝ) (t : ℝ) (h : 0 < N₁₀) : 0 < parentNumber N₁₀ lam₁ t := by
  rw [parentNumber_def]
  exact mul_pos h (Real.exp_pos _)

theorem parentNumber_ne_zero {N₁₀ lam₁ : ℝ} (hN : N₁₀ ≠ 0) (t : ℝ) :
    parentNumber N₁₀ lam₁ t ≠ 0 := by
  rw [parentNumber_def]
  exact mul_ne_zero hN (Real.exp_ne_zero _)

/-! ### Factorization of the daughter number

`N₂(t) = (λ₁/(λ₂-λ₁)) · N₁(t) · (1 - e^{-(λ₂-λ₁)t})`; this is the single algebraic
identity behind every long-time statement of the card. -/

theorem exp_split (c d : ℝ) (t : ℝ) :
    Real.exp (-(d * t)) = Real.exp (-(c * t)) * Real.exp (-((d - c) * t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem daughterNumber_eq_factor {N₁₀ lam₁ lam₂ : ℝ} (h : lam₂ - lam₁ ≠ 0) (t : ℝ) :
    daughterNumber N₁₀ lam₁ lam₂ t
      = (lam₁ / (lam₂ - lam₁)) * parentNumber N₁₀ lam₁ t
          * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
  rw [daughterNumber_def, parentNumber_def, exp_split lam₁ lam₂ t]
  field_simp

theorem daughterNumber_eq_factor' {N₁₀ lam₁ lam₂ : ℝ} (h : lam₂ - lam₁ ≠ 0) (t : ℝ) :
    daughterNumber N₁₀ lam₁ lam₂ t
      = (N₁₀ * Real.exp (-(lam₁ * t))) * (lam₁ / (lam₂ - lam₁))
          * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
  rw [daughterNumber_def, exp_split lam₁ lam₂ t]
  field_simp

/-! ### Closed forms of the two ratios -/

theorem numberRatio_zero (N₁₀ lam₁ lam₂ : ℝ) : numberRatio N₁₀ lam₁ lam₂ 0 = 0 := by
  rw [numberRatio_def, daughterNumber_def, parentNumber_def]
  simp

theorem numberRatio_eq {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h : lam₂ - lam₁ ≠ 0) (t : ℝ) :
    numberRatio N₁₀ lam₁ lam₂ t
      = (lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
  rw [numberRatio_def, daughterNumber_eq_factor h t, parentNumber_def]
  have hN1 : N₁₀ * Real.exp (-(lam₁ * t)) ≠ 0 := mul_ne_zero hN (Real.exp_ne_zero _)
  field_simp

theorem activityRatio_eq {N₁₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h1 : lam₁ ≠ 0)
    (h : lam₂ - lam₁ ≠ 0) (t : ℝ) :
    activityRatio N₁₀ lam₁ lam₂ t
      = (lam₂ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t))) := by
  rw [activityRatio_def, daughterActivity_def, parentActivity_def, daughterNumber_eq_factor h t,
    parentNumber_def]
  have hN1 : N₁₀ * Real.exp (-(lam₁ * t)) ≠ 0 := mul_ne_zero hN (Real.exp_ne_zero _)
  field_simp

theorem seededNumberRatio_eq {N₁₀ N₂₀ lam₁ lam₂ : ℝ} (hN : N₁₀ ≠ 0) (h : lam₂ - lam₁ ≠ 0)
    (t : ℝ) :
    seededNumberRatio N₁₀ N₂₀ lam₁ lam₂ t
      = (lam₁ / (lam₂ - lam₁)) * (1 - Real.exp (-((lam₂ - lam₁) * t)))
          + (N₂₀ / N₁₀) * Real.exp (-((lam₂ - lam₁) * t)) := by
  rw [seededNumberRatio_def, seededDaughterNumber_def, daughterNumber_eq_factor h t,
    parentNumber_def, exp_split lam₁ lam₂ t]
  have hN1 : N₁₀ * Real.exp (-(lam₁ * t)) ≠ 0 := mul_ne_zero hN (Real.exp_ne_zero _)
  field_simp

/-! ### The production–loss balance of the daughter

`dN₂/dt = λ₁N₁ - λ₂N₂` is the model's balance of production and loss; the closed form
satisfies it identically.  The algebraic content used below is the identity
`λ₁N₁ - λ₂N₂ = -(λ₁²N₁₀/(λ₂-λ₁)) e^{-λ₁t} + (λ₂λ₁N₁₀/(λ₂-λ₁)) e^{-λ₂t}`. -/

theorem rate_balance_eq {N₁₀ lam₁ lam₂ : ℝ} (h : lam₂ - lam₁ ≠ 0) (t : ℝ) :
    lam₁ * parentNumber N₁₀ lam₁ t - lam₂ * daughterNumber N₁₀ lam₁ lam₂ t
      = (-(lam₁ * lam₁ * N₁₀) / (lam₂ - lam₁)) * Real.exp (-(lam₁ * t))
          + (lam₂ * lam₁ * N₁₀ / (lam₂ - lam₁)) * Real.exp (-(lam₂ * t)) := by
  rw [daughterNumber_def, parentNumber_def]
  field_simp
  ring

/-! ### Decay of exponentials

Two parametric forms are needed: decay in the time variable at fixed rate, and decay in
the rate variable at fixed positive time (the secular limit `λ₂ → ∞`). -/

theorem tendsto_exp_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_id))

theorem tendsto_exp_decay_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(x * c))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hc tendsto_id))

theorem tendsto_exp_decay_shift (a c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-((x - a) * c))) atTop (nhds 0) := by
  have hshift : Tendsto (fun x : ℝ => (x - a) * c) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x - a) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-a) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    exact Tendsto.atTop_mul_const hc h1
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hshift)

theorem tendsto_one_sub_exp {c : ℝ} (hc : 0 < c) :    Tendsto (fun t : ℝ => 1 - Real.exp (-(c * t))) atTop (nhds 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_exp_decay hc)

theorem tendsto_div_sub_atTop (c : ℝ) :
    Tendsto (fun x : ℝ => c / (x - c)) atTop (nhds 0) := by
  have hsub : Tendsto (fun x : ℝ => x - c) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-c) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  exact Tendsto.div_atTop tendsto_const_nhds hsub

theorem eventually_gt_of_lt (c : ℝ) : ∀ᶠ x : ℝ in atTop, c < x := eventually_gt_atTop c

end EQChain
