/-
  FIRST — basic consequences of the energy-balance model.

  These lemmas unpack the first law, rewrite the work-by convention, and prove
  that `ΔU` and `Q + W` depend only on endpoints, that cyclic paths have zero
  internal-energy change, and that isolated paths have zero internal-energy
  change.  All results are conditional on the explicit `EnergyBalanceModel`
  field `energy_balance`; no additional physical premise is hidden.

  本文件证明能量平衡模型的基本推论：展开第一定律、改写对外做功约定、证明
  `ΔU` 与 `Q + W` 只依赖端点、循环过程内能变化为零、孤立过程内能变化为零。
  所有结论都以显式的 `EnergyBalanceModel` 字段 `energy_balance` 为条件，
  不隐藏任何额外物理前提。
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FIRST

open ChemLean.Kernel
open EnergyBalanceModel

/-- The first law in the card's `W`-on-the-system convention.

卡片“对体系做功”约定下的第一定律。 -/
theorem deltaU_eq_heat_add_work {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) : M.deltaU p = M.heat p + M.work p :=
  M.energy_balance p

/-- The first law in the `W_by = -W` convention: `ΔU = Q - W_by`.

`W_by = -W` 约定下的第一定律：`ΔU = Q - W_by`。 -/
theorem deltaU_eq_heat_sub_workBy {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) : M.deltaU p = M.heat p - M.workBy p := by
  rw [deltaU_eq_heat_add_work]
  unfold workBy
  ring

/-- `ΔU` is a state function in the sense that it depends only on the initial
and final thermodynamic states.

`ΔU` 是状态函数：它只依赖初态与末态。 -/
theorem deltaU_dependsOnlyOnEndpoints {Path : Type*}
    (M : EnergyBalanceModel Path) : DependsOnlyOnEndpoints M M.deltaU := by
  intro p q hi hf
  unfold deltaU
  rw [hi, hf]

/-- `Q + W` also depends only on the endpoints, because it equals `ΔU`.

`Q + W` 也只依赖端点，因为它等于 `ΔU`。 -/
theorem heat_add_work_dependsOnlyOnEndpoints {Path : Type*}
    (M : EnergyBalanceModel Path) :
    DependsOnlyOnEndpoints M (fun p => M.heat p + M.work p) := by
  intro p q hi hf
  change M.heat p + M.work p = M.heat q + M.work q
  rw [← deltaU_eq_heat_add_work M p, ← deltaU_eq_heat_add_work M q]
  exact deltaU_dependsOnlyOnEndpoints M p q hi hf

/-- For two paths with the same endpoints, `Q + W` has the same value; heat
and work can only compensate one another.

端点相同的两条路径具有相同的 `Q + W`；热量与功只能相互补偿。 -/
theorem heat_add_work_eq_of_same_endpoints {Path : Type*}
    (M : EnergyBalanceModel Path) {p q : Path}
    (hi : M.initial p = M.initial q) (hf : M.final p = M.final q) :
    M.heat p + M.work p = M.heat q + M.work q := by
  calc
    M.heat p + M.work p = M.deltaU p :=
      (deltaU_eq_heat_add_work M p).symm
    _ = M.deltaU q := deltaU_dependsOnlyOnEndpoints M p q hi hf
    _ = M.heat q + M.work q := deltaU_eq_heat_add_work M q

/-- For two paths with the same endpoints, equality of heat is equivalent to
equality of work.

端点相同的两条路径上，热量相等当且仅当功相等。 -/
theorem heat_eq_iff_work_eq_of_same_endpoints {Path : Type*}
    (M : EnergyBalanceModel Path) {p q : Path}
    (hi : M.initial p = M.initial q) (hf : M.final p = M.final q) :
    M.heat p = M.heat q ↔ M.work p = M.work q := by
  have hsum := heat_add_work_eq_of_same_endpoints M hi hf
  constructor
  · intro hQ
    linarith
  · intro hW
    linarith

/-- A path functional that factors through the endpoint pair is endpoint
determined.

若路径泛函可分解为端点对的函数，则它只依赖端点。 -/
theorem dependsOnlyOnEndpoints_of_factors {Path : Type*}
    (M : EnergyBalanceModel Path) {F : Path → ℝ}
    (f : ThermoState → ThermoState → ℝ)
    (h : ∀ p : Path, F p = f (M.initial p) (M.final p)) :
    DependsOnlyOnEndpoints M F := by
  intro p q hi hf
  rw [h p, h q, hi, hf]

/-- A cyclic path has zero internal-energy change.

循环过程的内能变化为零。 -/
theorem cycle_deltaU_eq_zero {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) (h : M.IsCycle p) : M.deltaU p = 0 := by
  unfold deltaU IsCycle at *
  rw [← h]
  ring

/-- For a cyclic path in the first convention, `Q = -W`.

在第一种符号约定下，循环过程满足 `Q = -W`。 -/
theorem cycle_heat_eq_neg_work {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) (h : M.IsCycle p) : M.heat p = -M.work p := by
  have h0 : M.deltaU p = 0 := cycle_deltaU_eq_zero M p h
  have hb : M.deltaU p = M.heat p + M.work p :=
    deltaU_eq_heat_add_work M p
  have hsum : M.heat p + M.work p = 0 := by
    rw [← hb]
    exact h0
  exact eq_neg_of_add_eq_zero_left hsum

/-- For a cyclic path, the heat equals minus the work done on the system; the
net exchange is zero.

循环过程中热量等于对体系做功的相反数，净交换为零。 -/
theorem cycle_heat_add_work_eq_zero {Path : Type*}
    (M : EnergyBalanceModel Path) (p : Path) (h : M.IsCycle p) :
    M.heat p + M.work p = 0 := by
  have hQ := cycle_heat_eq_neg_work M p h
  rw [hQ]
  ring

/-- An isolated path has zero internal-energy change.

孤立过程的内能变化为零。 -/
theorem isolated_deltaU_eq_zero {Path : Type*} (M : EnergyBalanceModel Path)
    (p : Path) (h : M.IsIsolated p) : M.deltaU p = 0 := by
  rcases h with ⟨hQ, hW⟩
  rw [deltaU_eq_heat_add_work, hQ, hW]
  ring

/-- An isolated path exchanges no net energy: `ΔU = 0` and `Q + W = 0`.

孤立过程没有净能量交换：`ΔU = 0` 且 `Q + W = 0`。 -/
theorem isolated_net_exchange_zero {Path : Type*}
    (M : EnergyBalanceModel Path) (p : Path) (h : M.IsIsolated p) :
    M.deltaU p = 0 ∧ M.heat p + M.work p = 0 := by
  rcases h with ⟨hQ, hW⟩
  constructor
  · exact isolated_deltaU_eq_zero M p ⟨hQ, hW⟩
  · rw [hQ, hW]
    ring

end FIRST
