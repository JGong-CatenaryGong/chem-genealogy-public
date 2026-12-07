import Statements

namespace RehmWeller

theorem drivingForce {e eps0 epsS : ℝ} (he : 0 < e) (h0 : 0 < eps0) (hs : 0 < epsS)
    (ox red x a : ℝ) (_ha : 0 < a) :
    (freeEnergy e eps0 epsS ox red x a).val =
      e * (ox - red) - x - e ^ 2 / (4 * Real.pi * eps0 * epsS * a) ∧
    (∀ y > x, (freeEnergy e eps0 epsS ox red y a).val <
      (freeEnergy e eps0 epsS ox red x a).val) ∧
    (∀ b, 0 < b → b < a → (freeEnergy e eps0 epsS ox red x b).val <
      (freeEnergy e eps0 epsS ox red x a).val) := by
  refine ⟨equation .., ?_, ?_⟩
  · intro y hy
    exact sub_lt_sub_right (sub_lt_sub_left hy _) _
  · intro b hb hba
    have hk : 0 < 4 * Real.pi * eps0 * epsS :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h0) hs
    exact sub_lt_sub_left
      (div_lt_div_of_pos_left (pow_pos he 2) (mul_pos hk hb)
        (mul_lt_mul_of_pos_left hba hk)) _

theorem comparisonWitness :
    (freeEnergy 1 1 1 0 0 2 2).val < (freeEnergy 1 1 1 0 0 1 2).val ∧
    (freeEnergy 1 1 1 0 0 1 1).val < (freeEnergy 1 1 1 0 0 1 2).val := by
  obtain ⟨_, hx, ha⟩ := drivingForce (e := 1) (eps0 := 1) (epsS := 1)
    (by norm_num) (by norm_num) (by norm_num) 0 0 1 2 (by norm_num)
  exact ⟨hx 2 (by norm_num), ha 1 (by norm_num) (by norm_num)⟩

end RehmWeller
