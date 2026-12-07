import Proofs.Derivatives
import Proofs.Barrier

namespace CNT

theorem critical_nucleus (γ g : ℝ) (hγ : 0 < γ) (hg : 0 < g) :
    let c := criticalRadius γ g
    let G := energy γ g
    0 < c ∧ G 0 = 0 ∧
    (∀ r : ℝ, 0 ≤ r → (deriv G r = 0 ↔ r = 0 ∨ r = c)) ∧
    deriv (deriv G) c = -8 * Real.pi * γ ∧ deriv (deriv G) c < 0 ∧
    G c = (physicalBarrier γ g).val ∧
    (∀ r : ℝ, 0 < r → r < c → 0 < deriv G r) ∧
    (∀ r : ℝ, c < r → deriv G r < 0) ∧
    (∀ r : ℝ, 0 ≤ r → r ≠ c → G r < G c) := by
  dsimp only
  have hc : 0 < criticalRadius γ g := div_pos (by positivity) hg
  have hgc : g * criticalRadius γ g = 2 * γ := by
    unfold criticalRadius
    field_simp
  have hsec : deriv (deriv (energy γ g)) (criticalRadius γ g) = -8 * Real.pi * γ := by
    rw [curvature, hgc]
    ring
  obtain ⟨hval, hmax⟩ := barrier_max γ g hγ hg
  refine ⟨hc, by simp [energy], ?_, hsec, by rw [hsec]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hγ,
    hval, ?_, ?_, fun r hr hne => (hmax r hr hne).trans_eq hval.symm⟩
  · intro r _
    rw [slope]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left
        exact (mul_eq_zero.mp h).resolve_left (by positivity)
      · right
        apply (eq_div_iff hg.ne').mpr
        linarith [mul_comm g r]
    · rintro (rfl | rfl)
      · simp
      · rw [hgc, sub_self, mul_zero]
  · intro r hr hrc
    rw [slope]
    exact mul_pos (mul_pos (by positivity) hr)
      (sub_pos.mpr (hgc ▸ mul_lt_mul_of_pos_left hrc hg))
  · intro r hrc
    rw [slope]
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (hc.trans hrc))
      (sub_neg.mpr (hgc ▸ mul_lt_mul_of_pos_left hrc hg))

end CNT
