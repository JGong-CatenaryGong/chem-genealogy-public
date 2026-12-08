/-
  FIRST — main statements for the First Law of Thermodynamics.

  The primary theorem `FIRST.first_law_consequences` bundles the card's
  consequences in one explicitly conditional result:

  * `ΔU = Q + W` with `W` work done on the system;
  * `ΔU = Q - W_by` for `W_by = -W`;
  * every cycle has `ΔU = 0` and `Q = -W`;
  * every isolated path has `Q = W = 0` and therefore `ΔU = 0`.

  `FIRST.endpoint_structure` records that `ΔU` and `Q + W` depend only on the
  endpoints, and that heat and work can only compensate one another.
  `FIRST.path_dependence_witness` is a concrete model in which two paths with
  the same endpoints have different heat and different work, and neither heat
  nor work is any function of the endpoint pair.  `FIRST.work_underdetermined`
  and `FIRST.arbitrary_work_compatible` record the card's disclaimer that the
  balance law alone does not fix the work value (in particular, it does not
  specify a reversible-work integral for an irreversible process).

  本文件给出热力学第一定律的主要陈述。主定理 `FIRST.first_law_consequences`
  将卡片的各项推论组合为一个显式条件结果：`ΔU = Q + W`；`W_by = -W` 时
  `ΔU = Q - W_by`；循环过程 `ΔU = 0` 且 `Q = -W`；孤立过程 `Q = W = 0`
  因而 `ΔU = 0`。`FIRST.endpoint_structure` 说明 `ΔU` 与 `Q + W` 只依赖
  端点，且热量与功只能相互补偿。`FIRST.path_dependence_witness` 给出具体
  模型：两条端点相同的路径具有不同的热量与功，且二者都不是端点对的函数。
  `FIRST.work_underdetermined` 与 `FIRST.arbitrary_work_compatible` 记录
  卡片的非声称：仅凭平衡定律不能确定功值，尤其不能为不可逆过程指定可逆功
  积分。
-/
import Proofs

namespace FIRST

open ChemLean.Kernel
open EnergyBalanceModel

/-- **Primary result**: the first law and its immediate sign, cycle and
isolated-system consequences, for every closed-system energy-balance model and
every path.

**主结果**：对每个封闭体系能量平衡模型与每条路径，第一定律及其符号、循环
与孤立体系的直接推论。 -/
theorem first_law_consequences {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) :
    M.deltaU p = M.heat p + M.work p ∧
    M.deltaU p = M.heat p - M.workBy p ∧
    (M.IsCycle p → M.deltaU p = 0 ∧ M.heat p = -M.work p) ∧
    (M.IsIsolated p → M.deltaU p = 0) := by
  refine ⟨deltaU_eq_heat_add_work M p, deltaU_eq_heat_sub_workBy M p, ?_, ?_⟩
  · intro hcycle
    exact ⟨cycle_deltaU_eq_zero M p hcycle, cycle_heat_eq_neg_work M p hcycle⟩
  · intro hisolated
    exact isolated_deltaU_eq_zero M p hisolated

/-- Endpoint structure of the first law: `ΔU` is a state function, `Q + W`
depends only on endpoints, and heat and work compensate one another between
paths with the same endpoints.

第一定律的端点结构：`ΔU` 是状态函数，`Q + W` 只依赖端点；端点相同的
不同路径之间，热量与功只能相互补偿。 -/
theorem endpoint_structure {Path : Type*} (M : EnergyBalanceModel Path) :
    DependsOnlyOnEndpoints M M.deltaU ∧
    DependsOnlyOnEndpoints M (fun p => M.heat p + M.work p) ∧
    (∀ p q : Path, M.initial p = M.initial q → M.final p = M.final q →
      (M.heat p = M.heat q ↔ M.work p = M.work q)) := by
  refine ⟨deltaU_dependsOnlyOnEndpoints M,
    heat_add_work_dependsOnlyOnEndpoints M, ?_⟩
  intro p q hi hf
  exact heat_eq_iff_work_eq_of_same_endpoints M hi hf

/-- Concrete path-dependence witness: two paths with the same endpoints and the
same `ΔU = 3` but different heat and work; moreover neither heat nor work is a
function of the endpoint pair in that model.

具体的路径相关性见证：两条端点相同、`ΔU = 3` 相同的路径具有不同的热量与
功；在该模型中，热量与功都不是端点对的函数。 -/
theorem path_dependence_witness :
    witnessModel.deltaU false = witnessModel.deltaU true ∧
    witnessModel.heat false ≠ witnessModel.heat true ∧
    witnessModel.work false ≠ witnessModel.work true ∧
    (¬ ∃ f : ThermoState → ThermoState → ℝ,
      ∀ p : Bool, witnessModel.heat p =
        f (witnessModel.initial p) (witnessModel.final p)) ∧
    (¬ ∃ f : ThermoState → ThermoState → ℝ,
      ∀ p : Bool, witnessModel.work p =
        f (witnessModel.initial p) (witnessModel.final p)) := by
  exact ⟨witness_deltaU_eq, witness_heat_ne, witness_work_ne,
    witness_heat_not_endpoint_function, witness_work_not_endpoint_function⟩

/-- The energy-balance law does not determine the work value: two models can
have the same endpoint states and the same internal-energy change but different
work.  This is the formal content of the card's disclaimer that the sign
conventions do not by themselves specify a reversible-work integral.

能量平衡定律不能确定功值：两个模型可以有相同的端点状态与相同的内能变化，
但功不同。这是卡片“符号约定本身不为不可逆过程指定可逆功积分”的形式内容。 -/
theorem work_underdetermined :
    ∃ M N : EnergyBalanceModel Unit,
      M.initial () = N.initial () ∧
      M.final () = N.final () ∧
      M.deltaU () = N.deltaU () ∧
      M.work () ≠ N.work () :=
  work_underdetermined_aux

/-- At fixed endpoint states and fixed internal-energy change, every real work
value is compatible with the first law (with heat adjusted accordingly).

在端点状态与内能变化固定时，任意实数值的功都可以与第一定律相容（热量相应
调整）。 -/
theorem arbitrary_work_compatible (u0 u1 w : ℝ) :
    ∃ M : EnergyBalanceModel Unit,
      M.initial () = witnessState u0 ∧
      M.final () = witnessState u1 ∧
      M.work () = w ∧ M.deltaU () = u1 - u0 :=
  arbitrary_work_compatible_aux u0 u1 w

end FIRST
