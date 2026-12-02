/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Algebraic proof module.

  This module contains the elementary real algebra behind the
  Michaelis–Menten quasi-steady-state computation.  Nothing here is a
  physical premise: every statement follows from the definitions in
  `Definitions.lean` and from the explicit sign hypotheses carried by
  `Mechanism`.

  The key algebraic step is `steadyState_linear_factor`: the exact
  steady-state balance `d[ES]/dt = 0` together with enzyme conservation
  `[E] + [ES] = E_T` is the linear equation

      (k₁ S + k₋₁ + k₂) [ES] = k₁ E_T S,

  whose solution is `[ES] = E_T S/(K_m + S)`.  The identity
  `k₁ K_m = k₋₁ + k₂` (`k1_mul_Km`) converts between the two algebraic
  normal forms.
-/
import Definitions

namespace QSSA

namespace Mechanism

variable (M : Mechanism)

/-! ## Sign conditions and the defining identities of `K_m`, `V_max` -/

/-- The Michaelis constant is positive. -/
theorem Km_pos : 0 < M.Km := by
  unfold Km
  exact div_pos (add_pos_of_nonneg_of_pos M.km1_nonneg M.k2_pos) M.k1_pos

/-- The maximal rate is positive. -/
theorem Vmax_pos : 0 < M.Vmax := by
  unfold Vmax
  exact mul_pos M.k2_pos M.ET_pos

/-- The defining identity `k₁ K_m = k₋₁ + k₂` of the Michaelis constant. -/
theorem k1_mul_Km : M.k1 * M.Km = M.km1 + M.k2 := by
  unfold Km
  field_simp [ne_of_gt M.k1_pos]

/-- The association rate constant is nonzero. -/
theorem k1_ne_zero : M.k1 ≠ 0 := ne_of_gt M.k1_pos

/-- For nonnegative substrate the QSSA denominator `K_m + S` is positive. -/
theorem Km_denom_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.Km + S := by
  have hKm := M.Km_pos
  linarith

/-- For nonnegative substrate the QSSA denominator `K_m + S` is nonzero. -/
theorem Km_denom_ne_zero {S : ℝ} (hS : 0 ≤ S) : M.Km + S ≠ 0 :=
  ne_of_gt (M.Km_denom_pos hS)

/-- The steady-state denominator `k₁ S + k₋₁ + k₂` is positive for
nonnegative substrate. -/
theorem k1S_add_km_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.k1 * S + (M.km1 + M.k2) := by
  have h1 : 0 ≤ M.k1 * S := mul_nonneg (le_of_lt M.k1_pos) hS
  have h2 : 0 < M.km1 + M.k2 := add_pos_of_nonneg_of_pos M.km1_nonneg M.k2_pos
  linarith

/-- The steady-state denominator `k₁ S + k₋₁ + k₂` is nonzero for
nonnegative substrate. -/
theorem k1S_add_km_ne_zero {S : ℝ} (hS : 0 ≤ S) :
    M.k1 * S + (M.km1 + M.k2) ≠ 0 :=
  ne_of_gt (M.k1S_add_km_pos hS)

/-! ## Solving the exact steady-state balance -/

/-- Solving the exact steady-state balance with enzyme conservation gives
the linear factorisation `(k₁ S + k₋₁ + k₂) [ES] = k₁ E_T S`. -/
theorem steadyState_linear_factor {S E ES : ℝ}
    (hsteady : M.esSteadyStateResidual E S ES = 0)
    (hmass : E + ES = M.ET) :
    (M.k1 * S + (M.km1 + M.k2)) * ES = M.k1 * M.ET * S := by
  have hE : E = M.ET - ES := by linarith
  have h := hsteady
  unfold esSteadyStateResidual at h
  rw [hE] at h
  nlinarith

/-- The steady-state balance solved explicitly for the complex
concentration: `[ES] = k₁ E_T S/(k₁ S + k₋₁ + k₂)`. -/
theorem qssaES_eq_solved {S E ES : ℝ} (hS : 0 ≤ S)
    (hsteady : M.esSteadyStateResidual E S ES = 0)
    (hmass : E + ES = M.ET) :
    ES = M.k1 * M.ET * S / (M.k1 * S + (M.km1 + M.k2)) := by
  have hfac := M.steadyState_linear_factor hsteady hmass
  rw [eq_div_iff (M.k1S_add_km_ne_zero hS)]
  nlinarith

/-! ## The QSSA rate and the Michaelis–Menten closed form -/

/-- The QSSA rate is the Michaelis–Menten closed form
`V_max S/(K_m + S)`. -/
theorem qssaRate_eq_closedForm (S : ℝ) :
    M.qssaRate S = M.Vmax * S / (M.Km + S) := by
  unfold qssaRate qssaES Vmax
  ring

/-- The QSSA rate equals the Michaelis–Menten rate `mmRate`. -/
theorem qssaRate_eq_mmRate (S : ℝ) : M.qssaRate S = M.mmRate S := by
  unfold mmRate
  exact M.qssaRate_eq_closedForm S

/-- The QSSA complex concentration is positive for positive substrate. -/
theorem qssaES_pos {S : ℝ} (hS : 0 < S) : 0 < M.qssaES S := by
  unfold qssaES
  exact div_pos (mul_pos M.ET_pos hS) (M.Km_denom_pos (le_of_lt hS))

/-- The QSSA complex concentration is nonnegative for nonnegative
substrate. -/
theorem qssaES_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaES S := by
  rcases eq_or_lt_of_le hS with h | h
  · rw [← h]
    unfold qssaES
    simp
  · exact le_of_lt (M.qssaES_pos h)

/-- The QSSA complex concentration is strictly below the total enzyme
concentration for nonnegative substrate. -/
theorem qssaES_lt_ET {S : ℝ} (hS : 0 ≤ S) : M.qssaES S < M.ET := by
  unfold qssaES
  rw [div_lt_iff₀ (M.Km_denom_pos hS)]
  have h : 0 < M.ET * M.Km := mul_pos M.ET_pos M.Km_pos
  nlinarith

/-- The QSSA free enzyme concentration is positive for nonnegative
substrate. -/
theorem qssaFreeEnzyme_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.qssaFreeEnzyme S := by
  unfold qssaFreeEnzyme
  exact div_pos (mul_pos M.ET_pos M.Km_pos) (M.Km_denom_pos hS)

/-- The QSSA free enzyme concentration is nonnegative for nonnegative
substrate. -/
theorem qssaFreeEnzyme_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaFreeEnzyme S :=
  le_of_lt (M.qssaFreeEnzyme_pos hS)

/-- The QSSA concentrations satisfy enzyme conservation
`[E]_qssa + [ES]_qssa = E_T`. -/
theorem qssaES_add_freeEnzyme {S : ℝ} (hS : 0 ≤ S) :
    M.qssaFreeEnzyme S + M.qssaES S = M.ET := by
  unfold qssaFreeEnzyme qssaES
  have hden : M.Km + S ≠ 0 := M.Km_denom_ne_zero hS
  field_simp [hden]

/-! ## Positivity, monotonicity and saturation of the QSSA rate -/

/-- At zero substrate the QSSA rate vanishes. -/
theorem qssaRate_zero : M.qssaRate 0 = 0 := by
  unfold qssaRate qssaES
  simp

/-- The QSSA rate is positive for positive substrate. -/
theorem qssaRate_pos {S : ℝ} (hS : 0 < S) : 0 < M.qssaRate S := by
  unfold qssaRate
  exact mul_pos M.k2_pos (M.qssaES_pos hS)

/-- The QSSA rate is nonnegative for nonnegative substrate. -/
theorem qssaRate_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaRate S := by
  rcases eq_or_lt_of_le hS with h | h
  · rw [← h]
    exact le_of_eq M.qssaRate_zero.symm
  · exact le_of_lt (M.qssaRate_pos h)

/-- The QSSA rate is bounded above by `V_max`. -/
theorem qssaRate_lt_Vmax {S : ℝ} (hS : 0 ≤ S) : M.qssaRate S < M.Vmax := by
  rw [M.qssaRate_eq_closedForm S]
  unfold Vmax
  rw [div_lt_iff₀ (M.Km_denom_pos hS)]
  have h : 0 < M.k2 * M.ET * M.Km := mul_pos (mul_pos M.k2_pos M.ET_pos) M.Km_pos
  nlinarith

/-- The QSSA rate difference in closed form; this is the algebraic core of
strict monotonicity in the substrate. -/
theorem qssaRate_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M.qssaRate b - M.qssaRate a =
      M.k2 * M.ET * M.Km * (b - a) / ((M.Km + a) * (M.Km + b)) := by
  have hda := M.Km_denom_ne_zero ha
  have hdb := M.Km_denom_ne_zero hb
  unfold qssaRate qssaES
  field_simp [hda, hdb]
  ring

/-- The QSSA rate expressed as `V_max (1 − K_m/(S + K_m))`. -/
theorem qssaRate_one_sub {S : ℝ} (hS : 0 ≤ S) :
    M.qssaRate S = M.Vmax * (1 - M.Km / (S + M.Km)) := by
  rw [M.qssaRate_eq_closedForm S]
  have hden : S + M.Km ≠ 0 := by
    have h := M.Km_denom_ne_zero hS
    rwa [add_comm] at h
  rw [show M.Km + S = S + M.Km by ring]
  field_simp [hden]
  ring

end Mechanism

end QSSA
