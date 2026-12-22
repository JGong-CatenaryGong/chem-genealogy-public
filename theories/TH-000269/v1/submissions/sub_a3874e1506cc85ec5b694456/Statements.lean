import Proofs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.NhdsWithin

open scoped Topology

namespace AGamow

/-- **Main theorem.** The Gamow action defined by the barrier integral equals the closed-form
WKB exponent factor:
`G = (κ / ħ) √(2μ / E) [arccos √δ − √(δ(1−δ))]`, `δ = R E / κ ∈ (0, 1)`. -/
theorem gamow_action_eq_closed_form (p : GamowParams) :
    gamowAction p = gamowExponent p p.delta := by
  simp only [gamowAction, gamowExponent, GamowParams.delta, GamowParams.outerRadius,
    barrierIntegrand]
  rw [gamow_barrier_integral p.kappa_pos p.energy_pos p.radius_pos p.radius_lt_turning]
  have hκE : (p.kappa.val / p.energy.val) * Real.sqrt p.energy.val
      = p.kappa.val / Real.sqrt p.energy.val := by
    have hE' : Real.sqrt p.energy.val ≠ 0 := ne_of_gt (Real.sqrt_pos.2 p.energy_pos)
    have hEne : p.energy.val ≠ 0 := p.energy_pos.ne'
    field_simp
    rw [sq, Real.mul_self_sqrt (le_of_lt p.energy_pos)]
  calc Real.sqrt (2 * p.mu.val) / p.hbar.val *
        ((p.kappa.val / p.energy.val) * Real.sqrt p.energy.val
          * gamowBracket (p.innerRadius.val / (p.kappa.val / p.energy.val)))
      = Real.sqrt (2 * p.mu.val) / p.hbar.val *
        (p.kappa.val / Real.sqrt p.energy.val
          * gamowBracket (p.innerRadius.val / (p.kappa.val / p.energy.val))) := by rw [hκE]
    _ = (p.kappa.val / p.hbar.val) * (Real.sqrt (2 * p.mu.val) / Real.sqrt p.energy.val)
        * gamowBracket (p.innerRadius.val / (p.kappa.val / p.energy.val)) := by ring
    _ = (p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val)
        * gamowBracket (p.innerRadius.val / (p.kappa.val / p.energy.val)) := by
        rw [Real.sqrt_div (mul_nonneg zero_le_two (le_of_lt p.mu_pos))]

/-- The shape factor tends to `π/2` as `δ → 0⁺`. -/
theorem gamowBracket_tendsto_pi_div_two :
    Filter.Tendsto (fun delta => gamowBracket delta) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have h1 : Filter.Tendsto (fun delta => Real.arccos (Real.sqrt delta)) (𝓝[>] 0)
      (𝓝 (Real.pi / 2)) := by
    have hsqrt : Filter.Tendsto (fun delta => Real.sqrt delta) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sqrt.tendsto 0)
    have h := (Real.continuous_arccos.tendsto 0).comp hsqrt
    simpa [Function.comp_def, Real.arccos_zero] using h
  have h2 : Filter.Tendsto (fun delta => Real.sqrt (delta * (1 - delta))) (𝓝[>] 0) (𝓝 0) := by
    have hpoly : Continuous fun delta : ℝ => delta * (1 - delta) := by continuity
    have hpoly' : Filter.Tendsto (fun delta : ℝ => delta * (1 - delta)) (𝓝 0) (𝓝 0) := by
      simpa using hpoly.tendsto 0
    have h : Filter.Tendsto (Real.sqrt ∘ fun delta : ℝ => delta * (1 - delta)) (𝓝[>] 0)
        (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_nhdsWithin_of_tendsto_nhds hpoly')
    simpa [Function.comp_def, Real.sqrt_zero] using h
  have h := h1.sub h2
  simpa [gamowBracket] using h

/-- **Asymptotic exponent.** In the small-δ (thin-barrier) limit, twice the closed-form exponent
is *exactly* `√(E_G / E)` with `E_G = 2 π² μ κ² / ħ²`:
`2 · (κ/ħ) √(2μ/E) (π/2) = √(E_G/E)`. -/
theorem gamow_asymptotic_exponent_eq (p : GamowParams) :
    2 * ((p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val) * (Real.pi / 2))
      = Real.sqrt (gamowEG p / p.energy.val) := by
  have hPnn : 0 ≤ Real.pi * p.kappa.val / p.hbar.val
      * Real.sqrt (2 * p.mu.val / p.energy.val) :=
    mul_nonneg (div_nonneg (mul_nonneg Real.pi_nonneg (le_of_lt p.kappa_pos))
      (le_of_lt p.hbar_pos)) (Real.sqrt_nonneg _)
  have h2eq : 2 * ((p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val)
      * (Real.pi / 2))
      = Real.pi * p.kappa.val / p.hbar.val * Real.sqrt (2 * p.mu.val / p.energy.val) := by
    ring
  rw [h2eq, ← Real.sqrt_sq hPnn]
  congr 1
  have h1 : Real.sqrt (2 * p.mu.val / p.energy.val) ^ 2
      = 2 * p.mu.val / p.energy.val :=
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (le_of_lt p.mu_pos))
      (le_of_lt p.energy_pos))
  rw [mul_pow, h1, gamowEG]
  ring

/-- **Conditional leading-exponent corollary.** Under the card's WKB leading-exponent assumption
(`WKBExponentModel`: `-log T δ = 2 G δ` for all `δ ∈ (0,1)`), the transmission exponent tends
to `√(E_G / E)` as `δ → 0⁺`. This stays a leading-exponent statement; no pre-exponential
attempt frequency, preformation factor, decay rate, or half-life is asserted. -/
theorem gamow_leading_exponent_limit {p : GamowParams} {T : ℝ → ℝ}
    (hwkb : WKBExponentModel p T) :
    Filter.Tendsto (fun delta => -Real.log (T delta)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (gamowEG p / p.energy.val))) := by
  have hset : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Ioo (-1) 1, Ioo_mem_nhds (by norm_num) (by norm_num),
      by rintro x ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩⟩
  have hlim : Filter.Tendsto (fun delta => 2 * gamowExponent p delta) (𝓝[>] 0)
      (𝓝 (2 * ((p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val)
        * (Real.pi / 2)))) := by
    exact (gamowBracket_tendsto_pi_div_two.const_mul
      ((p.kappa.val / p.hbar.val) * Real.sqrt (2 * p.mu.val / p.energy.val))).const_mul 2
  rw [← gamow_asymptotic_exponent_eq]
  exact hlim.congr' (by
    filter_upwards [hset] with delta hdelta
    exact (hwkb delta hdelta).symm)

/-- The Gamow action is strictly positive: the closed-form exponent is a product of positive
factors, using `gamowBracket_pos` on `δ ∈ (0, 1)`. -/
theorem gamow_action_pos (p : GamowParams) : 0 < gamowAction p := by
  rw [gamow_action_eq_closed_form]
  have h1 : 0 < p.kappa.val / p.hbar.val := div_pos p.kappa_pos p.hbar_pos
  have hμ := p.mu_pos
  have h2 : 0 < Real.sqrt (2 * p.mu.val / p.energy.val) :=
    Real.sqrt_pos.2 (div_pos (by positivity) p.energy_pos)
  have h3 : 0 < gamowBracket p.delta := gamowBracket_pos p.delta_mem_Ioo
  unfold gamowExponent
  exact mul_pos (mul_pos h1 h2) h3

end AGamow
