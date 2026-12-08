/-
  FIRST — definitions for the First Law of Thermodynamics.

  The card works with a closed system, internal energy `U`, heat `Q` supplied to
  the system, and work `W` done on the system.  A process is represented by an
  abstract path type `Path`; the path carries its initial state, final state,
  and the heat/work exchanged along it.  The energy-balance equation
  `ΔU = Q + W` is the defining field of `EnergyBalanceModel`, so every result
  below is explicitly conditional on the card's closed-system energy-balance
  model.  No topology, differentiability, time parameterization, or p-V
  geometry is assumed.

  本文件给出热力学第一定律的形式化定义。卡片考虑封闭体系的内能 `U`、输入
  体系的热量 `Q` 与对体系所做的功 `W`。过程用抽象路径类型 `Path` 表示，
  每条路径携带初态、末态以及沿途交换的热与功。能量平衡方程 `ΔU = Q + W`
  是 `EnergyBalanceModel` 的定义字段，因此以下所有结论都显式地以卡片的
  “封闭体系能量平衡模型”为前提。不假设拓扑、可微性、时间参数化或 p-V
  几何结构。
-/
import ChemLean.Kernel.Thermo
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FIRST

open ChemLean.Kernel

/-- A closed-system energy-balance model over an abstract path type `Path`.

Each path `p` has an initial state `initial p`, a final state `final p`, heat
`heat p` supplied to the system, and work `work p` done on the system.  The
field `energy_balance` is the first law itself in the card's sign convention:
`U(final p) - U(initial p) = heat p + work p`.

封闭体系能量平衡模型，路径类型为抽象类型 `Path`。每条路径 `p` 有初态
`initial p`、末态 `final p`、输入体系的热量 `heat p` 与对体系所做的功
`work p`。字段 `energy_balance` 就是卡片符号约定下的第一定律：
`U(末态) - U(初态) = heat p + work p`。 -/
structure EnergyBalanceModel (Path : Type*) where
  initial : Path → ThermoState
  final : Path → ThermoState
  heat : Path → ℝ
  work : Path → ℝ
  energy_balance : ∀ p : Path,
    (final p).U - (initial p).U = heat p + work p

namespace EnergyBalanceModel

/-- Internal-energy change along a path: `ΔU = U(final) - U(initial)`.

沿路径的内能变化：`ΔU = U(末态) - U(初态)`。 -/
def deltaU {Path : Type*} (M : EnergyBalanceModel Path) (p : Path) : ℝ :=
  (M.final p).U - (M.initial p).U

/-- Work done by the system, with the card's convention `W_by = -W`.

体系对外所做的功，按卡片约定 `W_by = -W`。 -/
def workBy {Path : Type*} (M : EnergyBalanceModel Path) (p : Path) : ℝ :=
  -M.work p

/-- A path is cyclic when its initial and final states coincide.

路径为循环过程，当且仅当初态与末态重合。 -/
def IsCycle {Path : Type*} (M : EnergyBalanceModel Path) (p : Path) : Prop :=
  M.initial p = M.final p

/-- A path is isolated when both heat and work exchanged are zero.

路径为孤立过程，当且仅当交换的热量与功均为零。 -/
def IsIsolated {Path : Type*} (M : EnergyBalanceModel Path) (p : Path) : Prop :=
  M.heat p = 0 ∧ M.work p = 0

/-- A path functional depends only on the endpoints when any two paths with the
same initial and final states give the same value.

路径泛函只依赖端点：任意两条初态、末态分别相同的路径给出相同的值。 -/
def DependsOnlyOnEndpoints {Path : Type*} (M : EnergyBalanceModel Path)
    (F : Path → ℝ) : Prop :=
  ∀ p q : Path, M.initial p = M.initial q → M.final p = M.final q →
    F p = F q

/-- Path dependence of a path functional is the negation of endpoint
dependence.

路径相关性是端点无关性的否定。 -/
def PathDependent {Path : Type*} (M : EnergyBalanceModel Path)
    (F : Path → ℝ) : Prop :=
  ¬ DependsOnlyOnEndpoints M F

end EnergyBalanceModel

open EnergyBalanceModel

/-- A concrete thermodynamic state with the given internal energy and otherwise
unit mechanical data.  Only the `U` field is used by the first-law results.

给定内能、其余力学量取单位值的具体热力学状态。第一定律的结果只使用 `U`
字段。 -/
def witnessState (u : ℝ) : ThermoState where
  T := 1
  P := 1
  V := 1
  U := u
  H := u + 1
  S := 0
  G := u + 1
  A := u
  T_pos := by norm_num
  P_pos := by norm_num
  V_pos := by norm_num

/-- A two-path witness with the same endpoints but different heat and work.

两条路径的初态、末态相同，但热量与功不同。路径 `false` 交换
`Q = 2, W = 1`，路径 `true` 交换 `Q = 1, W = 2`；两者内能变化均为 `3`。 -/
def witnessModel : EnergyBalanceModel Bool where
  initial := fun _ => witnessState 0
  final := fun _ => witnessState 3
  heat := fun b => if b then 1 else 2
  work := fun b => if b then 2 else 1
  energy_balance := by
    intro b
    cases b <;> norm_num [witnessState]

/-- A one-path model whose work value is an arbitrary parameter `w` and whose
heat is adjusted so that the first law holds.  The initial internal energy is
`u0` and the final internal energy is `u1`.

单路径模型：功值取任意参数 `w`，热量相应调整以保持第一定律。初态内能为
`u0`，末态内能为 `u1`。 -/
def constantModel (u0 u1 w : ℝ) : EnergyBalanceModel Unit where
  initial := fun _ => witnessState u0
  final := fun _ => witnessState u1
  heat := fun _ => (u1 - u0) - w
  work := fun _ => w
  energy_balance := by
    intro _
    simp [witnessState]

/-- A cyclic witness with `Q = 2`, `W = -2`, and `ΔU = 0`; neither exchange is
zero, so the cycle conclusion is not vacuous.

循环过程见证：`Q = 2`、`W = -2`、`ΔU = 0`；两者均非零，因此循环结论不是
空谈。 -/
def cycleModel : EnergyBalanceModel Unit where
  initial := fun _ => witnessState 5
  final := fun _ => witnessState 5
  heat := fun _ => 2
  work := fun _ => -2
  energy_balance := by
    intro _
    norm_num [witnessState]

/-- An isolated witness with `Q = 0`, `W = 0`, and equal endpoint internal
energies; it makes the isolated-system conclusion non-vacuous.

孤立过程见证：`Q = 0`、`W = 0`，且初末内能相等；用于说明孤立体系结论
并非空谈。 -/
def isolatedModel : EnergyBalanceModel Unit where
  initial := fun _ => witnessState 7
  final := fun _ => witnessState 7
  heat := fun _ => 0
  work := fun _ => 0
  energy_balance := by
    intro _
    norm_num [witnessState]

end FIRST
