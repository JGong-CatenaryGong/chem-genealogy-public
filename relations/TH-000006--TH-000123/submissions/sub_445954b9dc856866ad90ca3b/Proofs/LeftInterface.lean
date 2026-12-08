/-
  Interface copy of the accepted left theory TH-000006 v3
  "Jarzynski Equality" (submission sub_a3c823adb1f8608468502ca4,
  repo commit d8f858cecc4e76a18c14bcd37dec4ddd8778c577).

  Declaration names and signatures are copied verbatim from the accepted
  artifact.  Only the module imports are consolidated: the accepted files
  `Definitions.lean`, `Proofs/Check.lean` and `Statements.lean` are merged
  here so that this relation package can import both endpoints without the
  duplicate module name `Theory`.

  已接受左端理论 TH-000006 v3（提交 sub_a3c823adb1f8608468502ca4）的接口副本。
  声明名与签名逐字保留；仅合并模块导入，以便本关系工件同时引用两端。
-/
import ChemLean.Kernel.StatMech
import Mathlib.Data.Fintype.BigOperators


namespace Jarzynski
open ChemLean.Kernel
noncomputable section

def ensemble (e : Bool → ℝ) : DiscreteEnsemble Bool where
  energy := e
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := 1
  beta_pos := zero_lt_one
  nonempty := inferInstance

def initial := ensemble (fun i => if i then 1 else 0)
def final := ensemble (fun i => if i then 0 else 2)
def work (i : Bool) : ℝ := if i then -1 else 2
def deltaF : ℝ := -Real.log final.partitionFunction + Real.log initial.partitionFunction
def expWork : ℝ := initial.ensembleAverage (fun i => Real.exp (-initial.beta * work i))

theorem partition_values :
    initial.partitionFunction = 1 + Real.exp (-1) ∧
    final.partitionFunction = 1 + Real.exp (-2) := by
  simp [initial, final, ensemble, DiscreteEnsemble.partitionFunction,
    DiscreteEnsemble.boltzmannWeight, add_comm]

theorem probability_values :
    initial.prob false = 1 / initial.partitionFunction ∧
    initial.prob true = Real.exp (-1) / initial.partitionFunction := by
  simp [DiscreteEnsemble.prob, DiscreteEnsemble.boltzmannWeight, initial, ensemble]

end
end Jarzynski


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
