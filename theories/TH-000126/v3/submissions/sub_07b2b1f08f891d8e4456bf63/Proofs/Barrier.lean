import Definitions

namespace CNT

theorem barrier_max (γ g : ℝ) (hγ : 0 < γ) (hg : 0 < g) :
    energy γ g (criticalRadius γ g) = barrier γ g ∧
    ∀ r : ℝ, 0 ≤ r → r ≠ criticalRadius γ g → energy γ g r < barrier γ g := by
  have hrstar : 0 < criticalRadius γ g := by unfold criticalRadius; positivity
  have gap (r : ℝ) :
      barrier γ g - energy γ g r =
        (4 * Real.pi * g / 3) * (r - criticalRadius γ g)^2 * (r + criticalRadius γ g / 2) := by
    unfold barrier energy criticalRadius
    field_simp
    ring
  constructor
  · have h := gap (criticalRadius γ g)
    have hz : barrier γ g - energy γ g (criticalRadius γ g) = 0 := by simpa using h
    exact (sub_eq_zero.mp hz).symm
  · intro r hr hne
    apply sub_pos.mp
    rw [gap]
    exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (add_pos_of_nonneg_of_pos hr (half_pos hrstar))

theorem concrete_example :
    criticalRadius 1 1 = 2 ∧ energy 1 1 2 = 16 * Real.pi / 3 ∧
    energy 1 1 1 < energy 1 1 2 ∧ energy 1 1 3 < energy 1 1 2 := by
  have hc : criticalRadius 1 1 = 2 := by norm_num [criticalRadius]
  obtain ⟨hp, hmax⟩ := barrier_max 1 1 (by norm_num) (by norm_num)
  rw [hc] at hp hmax
  refine ⟨hc, hp.trans ?_, (hmax 1 (by norm_num) (by norm_num)).trans_eq hp.symm,
    (hmax 3 (by norm_num) (by norm_num)).trans_eq hp.symm⟩
  norm_num [barrier]

end CNT
