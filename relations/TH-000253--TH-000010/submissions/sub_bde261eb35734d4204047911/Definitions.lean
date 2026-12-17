/-
  Bridge definitions for the relation between

    TH-000253 (AIEDYN): Nonadiabatic Crossing and Funnel Dynamics, and
    TH-000010 (RACI): Restricted Access to Conical Intersection Mechanism.

  Candidate interface alignment.  AIEDYN defines an effective funnel hazard

      k_f(ν, γ) = ν * (1 - exp(-γ)),      γ = 2π V²/(ħ|α|),

  obtained from independent Landau–Zener attempts at a homogeneous Poisson
  attempt rate `ν`.  RACI defines the nonradiative rate

      k_nr(B_access) = A_nr * exp(-B_access/(k_B T))

  and the two-channel quantum yield `Φ = k_r/(k_r + k_nr)`.  Both rates have
  units of inverse time, and both cards compare a solution state with an
  aggregate state in which a nonradiative channel is suppressed.

  The explicit bridge `RateBridge` below identifies the two rate expressions at
  the two states (BP1) and records the shared positive parameters required by
  RACI (BP2).  It does **not** identify `ν` with `A_nr`, nor `γ` with
  `B_access/(k_B T)`: those naive identifications are analysed separately and
  are not used by the main theorem.  The strict barrier increase `B_sol < B_agg`
  is not a field of the bridge; it is derived in `Proofs.lean` from the left
  hazard inequality and the rate identification via RACI's bidirectional
  criterion.

  候选接口对齐。AIEDYN 定义有效漏斗风险率
  `k_f(ν, γ) = ν * (1 - exp(-γ))`（`γ = 2π V²/(ħ|α|)`，来自速率为 `ν` 的齐次
  Poisson 尝试过程上的独立 Landau–Zener 尝试）；RACI 定义非辐射速率
  `k_nr(B_access) = A_nr * exp(-B_access/(k_B T))` 与双通道量子产额
  `Φ = k_r/(k_r + k_nr)`。两个速率都以时间的倒数为单位，两张卡片都比较溶液相
  与聚集相中非辐射通道被抑制的情形。

  下述显式桥 `RateBridge` 在两个物态上识别这两个速率表达式（BP1），并记录
  RACI 所需的共享正参数（BP2）。它**不**把 `ν` 识别为 `A_nr`，也**不**把
  `γ` 识别为 `B_access/(k_B T)`；这两种朴素识别另行分析，且不被主定理使用。
  严格势垒升高 `B_sol < B_agg` 不是桥的字段，而是在 `Proofs.lean` 中由左侧
  风险率不等式与速率识别通过 RACI 的双向判据推出的。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace ChemRelation

/-- **Explicit rate bridge between AIEDYN and RACI.**

  The fields record:

  * `kr_pos`, `Anr_pos`, `kB_pos`, `T_pos`: the shared positive parameters of
    RACI (its assumptions A1 and A6–A8; the left side has no counterpart for
    `k_r`, `A_nr`, `T`, or `k_B`);
  * `rate_sol_eq`: at the solution state, the RACI nonradiative rate equals the
    AIEDYN effective funnel hazard (BP1);
  * `rate_agg_eq`: at the aggregate state, the RACI nonradiative rate equals the
    AIEDYN effective funnel hazard (BP1).

  The bridge is a proposition (all fields are proofs).  It is satisfiable for
  every left-hand aggregation scenario; see `ChemRelation.canonicalRateBridge`
  in `Proofs.lean`.  The equality of rates is the substantive bridge premise;
  it is not proved by either accepted artifact and remains an explicit
  hypothesis of `ChemRelation.Result`.

  **AIEDYN 与 RACI 之间的显式速率桥。** 字段记录 RACI 的共享正参数
  （`k_r`、`A_nr`、`k_B`、`T`；左侧无对应物），以及溶液相与聚集相上
  RACI 非辐射速率等于 AIEDYN 有效漏斗风险率（BP1）。桥是命题（所有字段
  均为证明）。它对每个左侧聚集情形都可满足，见 `Proofs.lean` 中的
  `ChemRelation.canonicalRateBridge`。速率相等是实质性桥前提，既不被任一已接受
  工件证明，也作为 `ChemRelation.Result` 的显式假设保留。 -/
structure RateBridge (γ νsol νagg Anr Bsol Bagg kr kB T : ℝ) : Prop where
  /-- The radiative rate shared by the two states is positive (RACI A1). -/
  kr_pos : 0 < kr
  /-- The nonradiative prefactor shared by the two states is positive
  (RACI premise gap A6). -/
  Anr_pos : 0 < Anr
  /-- The Boltzmann constant is positive (RACI premise gap A8). -/
  kB_pos : 0 < kB
  /-- The temperature is positive, i.e. on the absolute scale (RACI premise
  gap A7). -/
  T_pos : 0 < T
  /-- The RACI nonradiative rate at `Bsol` is the AIEDYN effective funnel
  hazard at `νsol` (BP1). -/
  rate_sol_eq :
    RACI.nonradiativeRate Anr Bsol kB T = AIEDYN.funnelHazard νsol γ
  /-- The RACI nonradiative rate at `Bagg` is the AIEDYN effective funnel
  hazard at `νagg` (BP1). -/
  rate_agg_eq :
    RACI.nonradiativeRate Anr Bagg kB T = AIEDYN.funnelHazard νagg γ

/-- Canonical solution-side barrier for the rate bridge:
`B_sol = -(k_B T) log(1 - exp(-γ))`.  Since `0 < γ`, the argument of the
logarithm lies in `(0, 1)`, so this is well defined.  The construction is a
mathematical representation of the rate ratio, not a physical assertion that
the access barrier equals this expression.

  速率桥的典范溶液相势垒 `B_sol = -(k_B T) log(1 - exp(-γ))`。因 `0 < γ`，
  对数自变量在 `(0,1)` 内，故有定义。该构造是对速率比的数学表示，不声称
  可达势垒在物理上等于这个表达式。 -/
def canonicalBsol (γ kB T : ℝ) : ℝ :=
  -(kB * T) * Real.log (1 - Real.exp (-γ))

/-- Canonical aggregate-side barrier for the rate bridge:
`B_agg = B_sol + (k_B T) log(ν_sol / ν_agg)`.  For `0 < ν_agg < ν_sol` this
is strictly larger than `canonicalBsol`.

  速率桥的典范聚集相势垒 `B_agg = B_sol + (k_B T) log(ν_sol / ν_agg)`。
  当 `0 < ν_agg < ν_sol` 时严格大于 `canonicalBsol`。 -/
def canonicalBagg (γ νsol νagg kB T : ℝ) : ℝ :=
  canonicalBsol γ kB T + (kB * T) * Real.log (νsol / νagg)

end ChemRelation

end
