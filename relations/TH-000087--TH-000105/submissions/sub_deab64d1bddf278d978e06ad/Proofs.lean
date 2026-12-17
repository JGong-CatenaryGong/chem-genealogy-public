import Statements

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

open scoped BigOperators

/-! ## Poisson side: squared amplitudes and Parseval -/

theorem fc_sq_amp (S : ℝ) (hS : 0 ≤ S) (v : ℕ) :
    FCPOIS.fcIntensity S v = (fcAmp S v) ^ 2 := by
  unfold fcAmp FCPOIS.fcIntensity
  have harg : 0 ≤ S ^ v / (Nat.factorial v : ℝ) :=
    div_nonneg (pow_nonneg hS v) (Nat.cast_nonneg _)
  have hsq : (Real.sqrt (S ^ v / (Nat.factorial v : ℝ))) ^ 2 =
      S ^ v / (Nat.factorial v : ℝ) :=
    Real.sq_sqrt harg
  have hexp : (Real.exp (-(S / 2))) ^ 2 = Real.exp (-S) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, hsq, hexp]

theorem fc_parseval (S : ℝ) (hS : 0 ≤ S) :
    ∑' v : ℕ, (fcAmp S v) ^ 2 = 1 := by
  have hfun : (fun v : ℕ => (fcAmp S v) ^ 2) = fun v : ℕ => FCPOIS.fcIntensity S v := by
    funext v
    exact (fc_sq_amp S hS v).symm
  rw [hfun]
  exact FCPOIS.fcIntensity_tsum_sum S

theorem fc_moments (S : ℝ) :
    (∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity S v = S) ∧
    (∑' v : ℕ, ((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v = S) :=
  ⟨FCPOIS.fcIntensity_tsum_mean S, FCPOIS.fcIntensity_tsum_variance S⟩

/-! ## Fano side: squared amplitude, maximum, bound, `q = 0` -/

theorem fano_sq_amp (D q eps : ℝ) :
    FANO.profile D q eps = D ^ 2 * fanoShape q eps := by
  unfold fanoShape fanoAmp FANO.profile
  have hden : (0 : ℝ) ≤ 1 + eps ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hden]
  ring

theorem fano_shape_max (q eps : ℝ) (hq : q ≠ 0) :
    fanoShape q eps = 1 + q ^ 2 ↔ eps = 1 / q := by
  have h := FANO.profile_eq_max_iff 1 q eps (by norm_num : (0 : ℝ) < 1) hq
  rw [fano_sq_amp 1 q eps] at h
  simpa using h

theorem fano_shape_le (q eps : ℝ) : fanoShape q eps ≤ 1 + q ^ 2 := by
  unfold fanoShape fanoAmp
  have hden : 0 < 1 + eps ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt (le_of_lt hden), div_le_iff₀ hden]
  nlinarith [sq_nonneg (1 - q * eps)]

theorem fano_strict_q0 (D : ℝ) (hD : 0 < D) (eps : ℝ) :
    FANO.profile D 0 eps < D ^ 2 := by
  rw [FANO.profile_q_zero]
  have hden : 0 < 1 + eps ^ 2 := by positivity
  have hratio : eps ^ 2 / (1 + eps ^ 2) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hfun : D ^ 2 * eps ^ 2 / (1 + eps ^ 2) = D ^ 2 * (eps ^ 2 / (1 + eps ^ 2)) := by ring
  rw [hfun]
  have hpow : (0 : ℝ) < D ^ 2 := pow_pos hD 2
  simpa using mul_lt_mul_of_pos_left hratio hpow

/-! ## Degenerate limits and distinguishability -/

theorem fc_delta_0 :
    FCPOIS.fcIntensity 0 0 = 1 ∧ ∀ v : ℕ, FCPOIS.fcIntensity 0 (v + 1) = 0 :=
  FCPOIS.nt_delta_at_zero

theorem fc_le_one (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : FCPOIS.fcIntensity S v ≤ 1 :=
  FCPOIS.fcIntensity_le_one S hS v

theorem fano_shape_gt_one : ∃ q eps : ℝ, 1 < fanoShape q eps := by
  refine ⟨2, 1 / 2, ?_⟩
  have hshape : fanoShape 2 (1 / 2) = 5 := by
    unfold fanoShape fanoAmp
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (1 / 2) ^ 2)]
    norm_num
  rw [hshape]
  norm_num

theorem distinguish :
    (∃ q eps : ℝ, 1 < fanoShape q eps) ∧
      (∀ (S : ℝ), 0 ≤ S → ∀ v : ℕ, FCPOIS.fcIntensity S v ≤ 1) :=
  ⟨fano_shape_gt_one, fun S hS v => fc_le_one S hS v⟩

/-- Composite result. -/
theorem Result : ResultStatement :=
  ⟨fc_sq_amp, fc_parseval, fc_moments, fano_sq_amp, fano_shape_max,
   fano_shape_le, fano_strict_q0, fc_delta_0, distinguish⟩

/-- Concrete witness. -/
theorem witness : witnessStatement := by
  have hshape2 : fanoShape 2 (1 / 2) = 5 := by
    unfold fanoShape fanoAmp
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (1 / 2) ^ 2)]
    norm_num
  have hshape0 : fanoShape 0 1 = 1 / 2 := by
    unfold fanoShape fanoAmp
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (1 : ℝ) ^ 2)]
    norm_num
  refine ⟨?_, hshape2, ?_, hshape0, ?_⟩
  · exact (fc_sq_amp 1 (by norm_num) 0).symm
  · rw [fano_sq_amp, hshape2]
    norm_num
  · rw [hshape2]
    norm_num

end ChemRelation
