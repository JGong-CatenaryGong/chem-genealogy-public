import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Basic

namespace STAB

theorem strict_fluctuations {X : Type*} [NormedAddCommGroup X]
    (Φ : X → ℝ) (admissible : Set X)
    (hbound : ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x ∈ admissible,
      ‖x‖ < r → c * ‖x‖ ^ 2 ≤ Φ x - Φ 0) :
    ∃ r > (0 : ℝ), ∀ x ∈ admissible, x ≠ 0 → ‖x‖ < r → Φ 0 < Φ x := by
  obtain ⟨r, hr, c, hc, hb⟩ := hbound
  refine ⟨r, hr, ?_⟩
  intro x hx hne hsmall
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) 2))
    (hb x hx hsmall))

theorem flat_potential :
    let Φ : ℝ → ℝ := fun _ => 0
    deriv (deriv Φ) 0 = 0 ∧
      ∀ r : ℝ, 0 < r → ∃ x : ℝ, x ≠ 0 ∧ ‖x‖ < r ∧ Φ x = Φ 0 := by
  dsimp only
  constructor
  · simp
  · intro r hr
    have hpos : 0 < r / 2 := half_pos hr
    exact ⟨r / 2, ne_of_gt hpos, by rw [Real.norm_eq_abs, abs_of_pos hpos]; exact half_lt_self hr, rfl⟩

noncomputable def energyVariation (fTT fTV fVV ds dv : ℝ) : ℝ :=
  -(ds + fTV * dv) ^ 2 / fTT + fVV * dv ^ 2

theorem variation_pos_iff (fTT fTV fVV : ℝ) :
    (∀ ds dv, ds ≠ 0 ∨ dv ≠ 0 → 0 < energyVariation fTT fTV fVV ds dv) ↔
      fTT < 0 ∧ 0 < fVV := by
  constructor
  · intro h
    have hthermal := h 1 0 (Or.inl one_ne_zero)
    have hmechanical := h (-fTV) 1 (Or.inr one_ne_zero)
    refine ⟨?_, by simpa [energyVariation] using hmechanical⟩
    have hratio : 0 < (-1 : ℝ) / fTT := by simpa [energyVariation] using hthermal
    exact (div_pos_iff.mp hratio).resolve_left (fun hp => (by norm_num : ¬(0 < (-1 : ℝ))) hp.1) |>.2
  · rintro ⟨ht, hv⟩ ds dv hn
    by_cases hz : dv = 0
    · subst dv
      have hs := hn.resolve_right (fun h => h rfl)
      simpa [energyVariation] using div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hs)) ht
    · exact add_pos_of_nonneg_of_pos
        (div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) ht.le)
        (mul_pos hv (sq_pos_of_ne_zero hz))

end STAB
