import Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Avrami
open Filter
open scoped Topology

theorem shape (k n : ℝ) (hk : 0 < k) (hn : 0 < n) :
    fraction k n 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ fraction k n t ∧ fraction k n t < 1) ∧
    StrictMonoOn (fraction k n) (Set.Ici 0) ∧
    Tendsto (fraction k n) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fraction, Real.zero_rpow hn.ne']
  · intro t ht
    have hnonneg := mul_nonneg hk.le (Real.rpow_nonneg ht n)
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)),
      sub_lt_self _ (Real.exp_pos _)⟩
  · intro s hs t _ hst
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs hst hn) hk))) _
  · have hpow := (tendsto_rpow_atTop hn).const_mul_atTop hk
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow
    unfold fraction
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

end Avrami
