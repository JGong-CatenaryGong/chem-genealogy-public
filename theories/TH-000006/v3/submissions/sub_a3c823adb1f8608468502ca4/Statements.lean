import Definitions

namespace Jarzynski
open ChemLean.Kernel

theorem work_average_ratio : expWork = final.partitionFunction / initial.partitionFunction := by
  have hz := initial.partitionFunction_pos.ne'
  have hc : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  unfold expWork DiscreteEnsemble.ensembleAverage
  rw [Fintype.sum_bool, probability_values.1, probability_values.2, partition_values.2]
  change Real.exp (-1) / initial.partitionFunction * Real.exp (-1 * -1) +
    1 / initial.partitionFunction * Real.exp (-1 * 2) = _
  norm_num only [neg_mul, one_mul, neg_neg]
  field_simp
  linarith

theorem two_state_equality :
    Real.exp (-initial.beta * deltaF) = expWork ∧
    expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1)) := by
  have hfree : Real.exp (-initial.beta * deltaF) =
      final.partitionFunction / initial.partitionFunction := by
    change Real.exp (-(1 : ℝ) * (-Real.log final.partitionFunction +
      Real.log initial.partitionFunction)) = _
    rw [show -(1 : ℝ) * (-Real.log final.partitionFunction + Real.log initial.partitionFunction)
      = Real.log final.partitionFunction - Real.log initial.partitionFunction by ring,
      Real.exp_sub, Real.exp_log final.partitionFunction_pos, Real.exp_log initial.partitionFunction_pos]
  exact ⟨hfree.trans work_average_ratio.symm, by rw [work_average_ratio, partition_values.1, partition_values.2]⟩

end Jarzynski
