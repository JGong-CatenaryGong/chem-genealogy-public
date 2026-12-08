import Definitions

namespace FGR

noncomputable def windowResponse (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (s : Set ℝ) (φ : ℝ → ℝ) : ℝ :=
  transition Ei ℏ ω V (s.indicator φ)

theorem window_selection (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (s : Set ℝ) (φ : ℝ → ℝ) :
    let e := selectedEnergy Ei ℏ ω
    (e ∈ s → windowResponse Ei ℏ ω V s φ =
      (2 * Real.pi / ℏ) * ‖V e‖ ^ 2 * φ e) ∧
    (e ∉ s → windowResponse Ei ℏ ω V s φ = 0) := by
  dsimp only
  unfold windowResponse
  rw [transition_eval]
  constructor
  · intro h
    rw [Set.indicator_of_mem h]
  · intro h
    rw [Set.indicator_of_notMem h, mul_zero]

end FGR
