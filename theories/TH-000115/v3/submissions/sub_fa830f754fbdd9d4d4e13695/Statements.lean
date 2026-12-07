import Definitions

namespace EQUIL
open ChemLean.Kernel

theorem mass_action {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (a : ι → Set.Ioi (0 : ℝ)) (μ μ₀ : ι → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T)
    (activity_law : ∀ i, μ i = μ₀ i + R * T * Real.log (a i : ℝ)) :
    reactionG r μ = reactionG r μ₀ + R * T * Real.log (quotient r a).Q ∧
    (reactionG r μ = 0 ↔ (quotient r a).Q = Real.exp (-reactionG r μ₀ / (R*T))) := by
  have shift : reactionG r μ = reactionG r μ₀ + R*T*Real.log (quotient r a).Q := by
    rw [log_quotient]
    unfold reactionG
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [activity_law]
    ring
  have hp := mul_pos hR hT
  refine ⟨shift, ?_⟩
  constructor
  · intro hz
    have hl : Real.log (quotient r a).Q = -reactionG r μ₀ / (R*T) := by
      apply (eq_div_iff hp.ne').2
      linarith [mul_comm (R*T) (Real.log (quotient r a).Q)]
    rw [← hl, Real.exp_log (quotient r a).Q_pos]
  · intro hq
    rw [shift, hq, Real.log_exp]
    field_simp
    ring

theorem kernel_equilibrium_iff {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (a : ι → Set.Ioi (0 : ℝ)) (μ μ₀ : ι → ℝ) (E : EquilibriumInterface)
    (activity_law : ∀ i, μ i = μ₀ i + E.constants.R * E.T * Real.log (a i : ℝ))
    (standard_match : reactionG r μ₀ = E.deltaGStd) :
    reactionG r μ = 0 ↔ (quotient r a).Q = E.K := by
  rw [(mass_action r a μ μ₀ _ _ E.constants.R_pos E.T_pos activity_law).2, standard_match]
  have hrt := (mul_pos E.constants.R_pos E.T_pos).ne'
  simp [EquilibriumInterface.deltaGStd, hrt, Real.exp_log E.K_pos, mul_div_cancel_left₀]

end EQUIL
