/-
  FIRST — concrete witness computations.

  The witness model has two paths with identical endpoints, `ΔU = 3` on both,
  but `Q = 2, W = 1` on one path and `Q = 1, W = 2` on the other.  This proves
  that heat and work are not determined by the endpoints in a model satisfying
  the first law.  A separate family with arbitrary work `w` shows that the
  energy-balance equation alone does not fix the value of work.

  本文件给出具体见证计算。见证模型的两条路径端点完全相同、两端 `ΔU = 3`，
  但一条路径 `Q = 2, W = 1`，另一条 `Q = 1, W = 2`。这说明在满足第一定律的
  模型中，热量与功不由端点决定。另一族功值任意的模型说明仅凭能量平衡方程
  不能确定功的数值。
-/
import Definitions
import Proofs.Basic
import Mathlib.Tactic.NormNum

namespace FIRST

open ChemLean.Kernel
open EnergyBalanceModel

/-! ### Two-path witness -/

/-- Both witness paths start at internal energy `0`.

见证模型的两条路径初态内能均为 `0`。 -/
theorem witness_initial_eq :
    witnessModel.initial false = witnessModel.initial true := rfl

/-- Both witness paths end at internal energy `3`.

见证模型的两条路径末态内能均为 `3`。 -/
theorem witness_final_eq :
    witnessModel.final false = witnessModel.final true := rfl

/-- Heat differs between the two witness paths.

两条见证路径的热量不同。 -/
theorem witness_heat_ne : witnessModel.heat false ≠ witnessModel.heat true := by
  norm_num [witnessModel]

/-- Work differs between the two witness paths.

两条见证路径的功不同。 -/
theorem witness_work_ne : witnessModel.work false ≠ witnessModel.work true := by
  norm_num [witnessModel]

/-- The internal-energy change is `3` on the first witness path.

第一条见证路径的内能变化为 `3`。 -/
theorem witness_deltaU_false : witnessModel.deltaU false = 3 := by
  simp [deltaU, witnessModel, witnessState]

/-- The internal-energy change is `3` on the second witness path.

第二条见证路径的内能变化为 `3`。 -/
theorem witness_deltaU_true : witnessModel.deltaU true = 3 := by
  simp [deltaU, witnessModel, witnessState]

/-- The two witness paths have the same internal-energy change.

两条见证路径的内能变化相同。 -/
theorem witness_deltaU_eq : witnessModel.deltaU false = witnessModel.deltaU true := by
  rw [witness_deltaU_false, witness_deltaU_true]

/-- On the two witness paths, heat and work compensate exactly.

在两条见证路径上，热量与功恰好相互补偿。 -/
theorem witness_heat_work_compensation :
    witnessModel.heat false + witnessModel.work false =
      witnessModel.heat true + witnessModel.work true := by
  norm_num [witnessModel]

/-- Heat is not endpoint determined in the witness model.

在见证模型中，热量不由端点决定。 -/
theorem witness_heat_pathDependent :
    PathDependent witnessModel witnessModel.heat := by
  intro h
  exact witness_heat_ne (h false true rfl rfl)

/-- Work is not endpoint determined in the witness model.

在见证模型中，功不由端点决定。 -/
theorem witness_work_pathDependent :
    PathDependent witnessModel witnessModel.work := by
  intro h
  exact witness_work_ne (h false true rfl rfl)

/-- No function of the endpoint pair can reproduce heat on every path of the
witness model.

在见证模型的每条路径上，不存在只依赖端点对的函数能够复现热量。 -/
theorem witness_heat_not_endpoint_function :
    ¬ ∃ f : ThermoState → ThermoState → ℝ,
      ∀ p : Bool, witnessModel.heat p =
        f (witnessModel.initial p) (witnessModel.final p) := by
  rintro ⟨f, hf⟩
  exact witness_heat_pathDependent
    (dependsOnlyOnEndpoints_of_factors witnessModel f hf)

/-- No function of the endpoint pair can reproduce work on every path of the
witness model.

在见证模型的每条路径上，不存在只依赖端点对的函数能够复现功。 -/
theorem witness_work_not_endpoint_function :
    ¬ ∃ f : ThermoState → ThermoState → ℝ,
      ∀ p : Bool, witnessModel.work p =
        f (witnessModel.initial p) (witnessModel.final p) := by
  rintro ⟨f, hf⟩
  exact witness_work_pathDependent
    (dependsOnlyOnEndpoints_of_factors witnessModel f hf)

/-! ### Arbitrary-work family -/

/-- The initial state of `constantModel u0 u1 w` is `witnessState u0`.

`constantModel u0 u1 w` 的初态为 `witnessState u0`。 -/
theorem constantModel_initial (u0 u1 w : ℝ) :
    (constantModel u0 u1 w).initial () = witnessState u0 := rfl

/-- The final state of `constantModel u0 u1 w` is `witnessState u1`.

`constantModel u0 u1 w` 的末态为 `witnessState u1`。 -/
theorem constantModel_final (u0 u1 w : ℝ) :
    (constantModel u0 u1 w).final () = witnessState u1 := rfl

/-- The work value of `constantModel u0 u1 w` is `w`.

`constantModel u0 u1 w` 的功值为 `w`。 -/
theorem constantModel_work (u0 u1 w : ℝ) :
    (constantModel u0 u1 w).work () = w := rfl

/-- The internal-energy change of `constantModel u0 u1 w` is `u1 - u0`.

`constantModel u0 u1 w` 的内能变化为 `u1 - u0`。 -/
theorem constantModel_deltaU (u0 u1 w : ℝ) :
    (constantModel u0 u1 w).deltaU () = u1 - u0 := by
  simp [deltaU, constantModel, witnessState]

/-- Every real work value is compatible with the first law at fixed endpoint
states and fixed internal-energy change.

在端点状态与内能变化都固定时，任意实数值的功都可以与第一定律相容。 -/
theorem arbitrary_work_compatible_aux (u0 u1 w : ℝ) :
    ∃ M : EnergyBalanceModel Unit,
      M.initial () = witnessState u0 ∧
      M.final () = witnessState u1 ∧
      M.work () = w ∧ M.deltaU () = u1 - u0 := by
  refine ⟨constantModel u0 u1 w, rfl, rfl, rfl, ?_⟩
  exact constantModel_deltaU u0 u1 w

/-- There are two first-law models with identical endpoint states and identical
internal-energy change, but different work values.

存在两个第一定律模型，端点状态与内能变化完全相同，但功值不同。 -/
theorem work_underdetermined_aux :
    ∃ M N : EnergyBalanceModel Unit,
      M.initial () = N.initial () ∧
      M.final () = N.final () ∧
      M.deltaU () = N.deltaU () ∧
      M.work () ≠ N.work () := by
  refine ⟨constantModel 0 1 0, constantModel 0 1 5, rfl, rfl, ?_, ?_⟩
  · rw [constantModel_deltaU, constantModel_deltaU]
  · norm_num [constantModel]

/-! ### Cycle and isolated witnesses -/

/-- The cycle witness really is a cycle.

循环见证确实为循环过程。 -/
theorem cycleModel_isCycle : cycleModel.IsCycle () := rfl

/-- The cycle witness has `ΔU = 0`.

循环见证的内能变化为零。 -/
theorem cycleModel_deltaU_zero : cycleModel.deltaU () = 0 :=
  cycle_deltaU_eq_zero cycleModel () cycleModel_isCycle

/-- On the cycle witness, `Q = -W`.

在循环见证上 `Q = -W`。 -/
theorem cycleModel_heat_eq_neg_work : cycleModel.heat () = -cycleModel.work () :=
  cycle_heat_eq_neg_work cycleModel () cycleModel_isCycle

/-- The cycle witness has nonzero heat and work exchanges.

循环见证的热量与功交换均非零。 -/
theorem cycleModel_values :
    cycleModel.heat () = 2 ∧ cycleModel.work () = -2 := by
  constructor <;> norm_num [cycleModel]

/-- The isolated witness really is isolated.

孤立见证确实为孤立过程。 -/
theorem isolatedModel_isIsolated : isolatedModel.IsIsolated () := ⟨rfl, rfl⟩

/-- The isolated witness has `ΔU = 0`.

孤立见证的内能变化为零。 -/
theorem isolatedModel_deltaU_zero : isolatedModel.deltaU () = 0 :=
  isolated_deltaU_eq_zero isolatedModel () isolatedModel_isIsolated

end FIRST
