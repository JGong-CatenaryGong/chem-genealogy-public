import Definitions
import Mathlib.Tactic.NormNum

namespace Avrami

theorem half_value (k n : ℝ) (hk : 0 < k) (hn : 0 < n) :
    0 < halfTime k n ∧ fraction k n (halfTime k n) = 1/2 := by
  have hbase : 0 < Real.log 2 / k := div_pos (Real.log_pos (by norm_num)) hk
  refine ⟨Real.rpow_pos_of_pos hbase _, ?_⟩
  have hpow : (halfTime k n)^n = Real.log 2 / k := by
    simpa only [halfTime, one_div] using Real.rpow_inv_rpow hbase.le hn.ne'
  have hprod : k * (halfTime k n)^n = Real.log 2 := by
    rw [hpow]
    field_simp
  rw [fraction, hprod, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem fractional_example :
    halfTime (Real.log 2 / 2) (1/2) = 4 ∧ fraction (Real.log 2 / 2) (1/2) 4 = 1/2 := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hratio : Real.log 2 / (Real.log 2 / 2) = 2 := by field_simp
  have hfour : halfTime (Real.log 2 / 2) (1/2) = 4 := by
    norm_num [halfTime, hratio, ← Real.rpow_natCast]
  exact ⟨hfour, hfour ▸ (half_value (Real.log 2 / 2) (1/2) (by positivity) (by norm_num)).2⟩

end Avrami
