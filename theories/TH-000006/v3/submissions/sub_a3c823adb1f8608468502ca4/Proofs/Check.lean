import Definitions

namespace Jarzynski

theorem nontrivial_ratio :
    0 < final.partitionFunction / initial.partitionFunction ∧
    final.partitionFunction / initial.partitionFunction < 1 ∧
    (∀ i, 0 < initial.prob i) ∧ (∑ i, initial.prob i) = 1 := by
  refine ⟨div_pos final.partitionFunction_pos initial.partitionFunction_pos,
    (div_lt_one initial.partitionFunction_pos).mpr ?_, initial.prob_pos, initial.sum_prob_eq_one⟩
  rw [partition_values.1, partition_values.2]
  linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]

end Jarzynski
