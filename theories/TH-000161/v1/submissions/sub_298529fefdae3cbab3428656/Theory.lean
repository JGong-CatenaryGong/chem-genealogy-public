/-
  FIRST — root module for TH-000161, the First Law of Thermodynamics and
  Energy Conservation.

  Model / 模型:
  A closed-system energy-balance model over an abstract path type `Path`.
  Each path has initial and final states in `ChemLean.Kernel.ThermoState`,
  heat supplied to the system, and work done on the system.  The first law is
  the explicit structure field `EnergyBalanceModel.energy_balance`:
  `U(final) - U(initial) = Q + W`.  No topology, differentiability, time
  parameterization, or p-V geometry is assumed.

  封闭体系能量平衡模型，路径类型为抽象类型 `Path`。每条路径的初态与末态
  取自 `ChemLean.Kernel.ThermoState`，并携带输入体系的热量与对体系所做的功。
  第一定律是显式结构字段 `EnergyBalanceModel.energy_balance`：
  `U(末态) - U(初态) = Q + W`。不假设拓扑、可微性、时间参数化或 p-V 几何。

  Established / 已建立:
  * `FIRST.first_law_consequences`: `ΔU = Q + W`; with `W_by = -W`,
    `ΔU = Q - W_by`; cycles satisfy `ΔU = 0` and `Q = -W`; isolated paths
    satisfy `Q = W = 0` and `ΔU = 0`.
  * `FIRST.endpoint_structure`: `ΔU` and `Q + W` depend only on endpoints;
    heat and work can only compensate one another between paths with the same
    endpoints.
  * `FIRST.path_dependence_witness`: two paths with the same endpoints and the
    same `ΔU = 3` have different heat (`2` vs `1`) and different work (`1` vs
    `2`); neither is a function of the endpoint pair in that model.
  * `FIRST.work_underdetermined`: the balance law alone leaves the work value
    underdetermined at fixed endpoint states and fixed `ΔU`.
  * `FIRST.arbitrary_work_compatible`: every real work value is compatible
    with the balance law when heat is adjusted.

  Not claimed / 未声称:
  * no reversible-work formula `W = -∫ p dV`, and in particular no claim that
    the sign convention fixes the work integral for an irreversible process;
  * no path concatenation, differentiability, time parameterization, or p-V
    geometry;
  * no universal theorem that heat and work are path dependent in every
    energy-balance model; path dependence is exhibited by an explicit witness,
    because the algebraic balance alone also admits models with constant
    exchange;
  * no entropy, temperature, or second-law claim beyond the fields already
    present in `ThermoState`.

  本工件不声称可逆功公式 `W = -∫ p dV`，也不声称符号约定为不可逆过程指定
  功积分；不形式化路径拼接、可微性、时间参数化或 p-V 几何；不在所有能量
  平衡模型中普遍证明热量与功路径相关，而是给出显式见证，因为纯代数平衡也
  允许交换量恒定的模型；除 `ThermoState` 已有字段外不引入熵、温度或第二
  定律结论。

  The artifact contains no proof placeholders, no project-defined logical
  assumptions, no evaluator-based decision procedure, and no non-standard
  compiler extensions.  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0),
  kernel-1.0.0.
-/
import Statements
