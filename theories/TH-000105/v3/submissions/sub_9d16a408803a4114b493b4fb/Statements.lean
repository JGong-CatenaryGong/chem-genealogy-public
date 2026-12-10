/-
Fano lineshape (TH-000105): individual statements about the ideal isolated
profile.

Each theorem isolates one clause of the theory card: the destructive-interference
zero, the two limits `ε → ±∞`, the global bound, the finite maximum at `1/q` with
its uniqueness, and the symmetric antiresonance at `q = 0`. The energy-axis
counterparts translate `ε` back through `ε = 2 (E - E_r) / Γ`.
-/
import Definitions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace FANO

open Filter Topology

/-- Destructive interference: the profile vanishes at `ε = -q`. -/
theorem profile_zero (D q : ℝ) : profile D q (-q) = 0 := by
  unfold profile
  have h : q + -q = 0 := by ring
  rw [h]
  simp

/-- The profile approaches the continuum value `D^2` as `ε → +∞`. -/
theorem profile_tendsto_atTop (D q : ℝ) :
    Tendsto (fun ε : ℝ => profile D q ε) atTop (𝓝 (D ^ 2)) := by
  have hG : Tendsto (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1))
      (𝓝 0) (𝓝 (D ^ 2)) := by
    have hc : ContinuousAt (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hcomp : Tendsto (fun ε : ℝ => D ^ 2 * (q * (1 / ε) + 1) ^ 2 / ((1 / ε) ^ 2 + 1))
      atTop (𝓝 (D ^ 2)) := hG.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with ε hε
  unfold profile
  field_simp

/-- The profile approaches the continuum value `D^2` as `ε → -∞`. -/
theorem profile_tendsto_atBot (D q : ℝ) :
    Tendsto (fun ε : ℝ => profile D q ε) atBot (𝓝 (D ^ 2)) := by
  have hG : Tendsto (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1))
      (𝓝 0) (𝓝 (D ^ 2)) := by
    have hc : ContinuousAt (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) atBot (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atBot_zero (𝕜 := ℝ))
  have hcomp : Tendsto (fun ε : ℝ => D ^ 2 * (q * (1 / ε) + 1) ^ 2 / ((1 / ε) ^ 2 + 1))
      atBot (𝓝 (D ^ 2)) := hG.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ne_atBot (0 : ℝ)] with ε hε
  unfold profile
  field_simp

/-- Global bound: for a nonnegative scale the profile never exceeds `D^2 (1 + q^2)`. -/
theorem profile_le_max (D q ε : ℝ) (hD : 0 ≤ D) :
    profile D q ε ≤ D ^ 2 * (1 + q ^ 2) := by
  have hden : 0 < 1 + ε ^ 2 := one_add_sq_pos ε
  have hsq : (q + ε) ^ 2 ≤ (1 + q ^ 2) * (1 + ε ^ 2) := by
    nlinarith [sq_nonneg (1 - q * ε)]
  rw [profile, div_le_iff₀ hden]
  calc D ^ 2 * (q + ε) ^ 2
      ≤ D ^ 2 * ((1 + q ^ 2) * (1 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg D)
    _ = D ^ 2 * (1 + q ^ 2) * (1 + ε ^ 2) := by ring

/-- The asymmetric maximum: for `q ≠ 0` the profile attains the value
`D^2 (1 + q^2)` at `ε = 1/q`. -/
theorem profile_at_inv (D q : ℝ) (hq : q ≠ 0) :
    profile D q (1 / q) = D ^ 2 * (1 + q ^ 2) := by
  unfold profile
  have hden : (1 + (1 / q) ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos (1 / q))
  rw [div_eq_iff hden]
  field_simp
  ring

/-- For a positive scale and `q ≠ 0`, the value `D^2 (1 + q^2)` is attained only at
`ε = 1/q`: the maximum position is unique. -/
theorem profile_eq_max_iff (D q ε : ℝ) (hD : 0 < D) (hq : q ≠ 0) :
    profile D q ε = D ^ 2 * (1 + q ^ 2) ↔ ε = 1 / q := by
  constructor
  · intro h
    have hden : (1 + ε ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos ε)
    have hleft : profile D q ε * (1 + ε ^ 2) = D ^ 2 * (q + ε) ^ 2 := by
      unfold profile
      exact div_mul_cancel₀ _ hden
    have hmul : D ^ 2 * (q + ε) ^ 2 = D ^ 2 * (1 + q ^ 2) * (1 + ε ^ 2) := by
      rw [← hleft, h]
    have hDne : D ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hsq : (q + ε) ^ 2 = (1 + q ^ 2) * (1 + ε ^ 2) := by
      refine mul_left_cancel₀ hDne ?_
      rw [hmul]
      ring
    have hident : (1 + q ^ 2) * (1 + ε ^ 2) - (q + ε) ^ 2 = (1 - q * ε) ^ 2 := by
      ring
    have hzero : (1 - q * ε) ^ 2 = 0 := by linarith
    have hlin : 1 - q * ε = 0 := sq_eq_zero_iff.mp hzero
    have hone : ε * q = 1 := by linarith
    rw [eq_div_iff hq]
    exact hone
  · intro h
    rw [h]
    exact profile_at_inv D q hq

/-- Every non-maximal reduced energy gives a strictly smaller value: the maximum at
`ε = 1/q` is strict. -/
theorem profile_lt_max_of_ne (D q ε : ℝ) (hD : 0 < D) (hq : q ≠ 0) (h : ε ≠ 1 / q) :
    profile D q ε < D ^ 2 * (1 + q ^ 2) := by
  refine lt_of_le_of_ne (profile_le_max D q ε (le_of_lt hD)) ?_
  intro hcontra
  exact h ((profile_eq_max_iff D q ε hD hq).mp hcontra)

/-- The `q = 0` limit reduces to the symmetric antiresonance
`D^2 ε^2 / (1 + ε^2)`. -/
theorem profile_q_zero (D : ℝ) (ε : ℝ) :
    profile D 0 ε = D ^ 2 * ε ^ 2 / (1 + ε ^ 2) := by
  unfold profile
  ring_nf

/-- The `q = 0` antiresonance is symmetric: `F_0(-ε) = F_0(ε)`. -/
theorem profile_q_zero_even (D : ℝ) (ε : ℝ) :
    profile D 0 (-ε) = profile D 0 ε := by
  unfold profile
  ring_nf

/-- At `q = 0` the profile vanishes at `ε = 0` (the antiresonance dip). -/
theorem profile_q_zero_zero (D : ℝ) : profile D 0 0 = 0 := by
  unfold profile
  simp

/-- Energy-axis form of the zero: `ε = -q` corresponds to `E = E_r - q Γ / 2`. -/
theorem reducedEnergy_eq_neg_iff (Γ E_r q E : ℝ) (hΓ : Γ ≠ 0) :
    reducedEnergy Γ E_r E = -q ↔ E = E_r - q * Γ / 2 := by
  unfold reducedEnergy
  rw [div_eq_iff hΓ]
  constructor <;> intro h <;> linarith

/-- The physical energy at which the lineshape vanishes is `E_r - q Γ / 2`. -/
theorem lineShape_zero_iff (D q Γ E_r E : ℝ) (hD : D ≠ 0) (hΓ : Γ ≠ 0) :
    lineShape D q Γ E_r E = 0 ↔ E = E_r - q * Γ / 2 := by
  unfold lineShape
  rw [profile_eq_zero_iff D q (reducedEnergy Γ E_r E) hD]
  exact reducedEnergy_eq_neg_iff Γ E_r q E hΓ

/-- Energy-axis form of the maximum: for `q ≠ 0` the profile attains `D^2 (1 + q^2)`
at `E = E_r + Γ / (2 q)` and nowhere exceeds it. -/
theorem lineShape_max_at (D q Γ E_r : ℝ) (hD : 0 ≤ D) (hq : q ≠ 0) (hΓ : Γ ≠ 0) :
    lineShape D q Γ E_r (E_r + Γ / (2 * q)) = D ^ 2 * (1 + q ^ 2) ∧
      ∀ E : ℝ, lineShape D q Γ E_r E ≤ D ^ 2 * (1 + q ^ 2) := by
  constructor
  · have hred : reducedEnergy Γ E_r (E_r + Γ / (2 * q)) = 1 / q := by
      unfold reducedEnergy
      field_simp
      ring
    unfold lineShape
    rw [hred]
    exact profile_at_inv D q hq
  · intro E
    exact profile_le_max D q (reducedEnergy Γ E_r E) hD

end FANO

