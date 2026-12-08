import Definitions

namespace FGR
open ChemLean.Kernel

theorem photon_absorption (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hρ : 0 ≤ ρ (selectedEnergy Ei ℏ ω)) :
    let Ef := selectedEnergy Ei ℏ ω
    Ei < Ef ∧ Ef - Ei - ℏ * ω = 0 ∧
    (∀ φ : ℝ → ℝ, transition Ei ℏ ω V φ = (2 * Real.pi / ℏ) * ‖V Ef‖^2 * φ Ef) ∧
    totalRate Ei ℏ ω V ρ = (2 * Real.pi / ℏ) * ‖V Ef‖^2 * ρ Ef ∧
    0 ≤ totalRate Ei ℏ ω V ρ ∧
    (totalRate Ei ℏ ω V ρ = 0 ↔ V Ef = 0 ∨ ρ Ef = 0) := by
  dsimp only
  have hpre : 0 < 2 * Real.pi / ℏ := div_pos (mul_pos (by norm_num) Real.pi_pos) hℏ
  have ht := transition_eval Ei ℏ ω V ρ
  change totalRate Ei ℏ ω V ρ = _ at ht
  refine ⟨lt_add_of_pos_right _ (mul_pos hℏ hω), by unfold selectedEnergy; ring,
    transition_eval Ei ℏ ω V, ht, ?_, ?_⟩
  · rw [ht]
    exact mul_nonneg (mul_nonneg hpre.le (sq_nonneg _)) hρ
  · rw [ht]
    simp [mul_eq_zero, hpre.ne']

theorem spectral_level_rate (M : SpectralModel) (i : ℕ) (ℏ ω : ℝ)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ) :
    totalRate (M.energy i) ℏ ω V ρ =
      (2 * Real.pi / ℏ) * ‖V (M.energy i + ℏ * ω)‖^2 * ρ (M.energy i + ℏ * ω) :=
  transition_eval _ _ _ _ _

end FGR
