/-
  Entry module for the relation between TH-000252 (Aggregation Structure to
  Accessible-Configuration Confinement) and TH-000085 (Molecular-Mechanics
  Force Field).

  The relation is `conditionalComposition`: the left abstract monotonicity
  theory (`ChemLean.AIES`) is applied to the right molecular-mechanics
  steric-energy landscape (`MM.stericEnergy ff` on `MM.Pos ι`) by taking the
  left base potential `F0` to be the right steric energy
  (`ChemRelation.mmPotential`), the solution confinement potential to be zero
  (`ChemRelation.zeroPotential`), and the aggregate confinement potential to be
  an externally supplied pointwise nonnegative potential `U_agg` under the
  explicit bridge premise `ChemRelation.bridgePremise U_sol U_agg`
  (`U_sol = 0` and `0 ≤ U_agg`).

  Summary of proved content (`ChemRelation.Result`):

  * `ChemRelation.mm_effectivePotential_order`: on the MM landscape
    `F_sol = V + U_sol ≤ V + U_agg = F_agg` pointwise;
  * `ChemRelation.mm_accessibleDomain_subset`: for every cutoff `E`,
    `{q | V(q) + U_agg(q) ≤ E} ⊆ {q | V(q) ≤ E}`;
  * `ChemRelation.mm_barrier_mono`: for any funnel `C`, cutoff `E`, reference
    `F_R` and the left finiteness hypotheses,
    `B_sol(E) ≤ B_agg(E)`;
  * `ChemRelation.mm_globalMin_composition`: if `x` is a global minimizer of
    the steric energy with `x ∈ C`, `U_sol(x) = U_agg(x) = 0`, `V(x) ≤ E`,
    then `x` lies in both accessible domains, both `BarrierFinite` hypotheses
    hold, and both barriers equal `V(x) - F_R`;
  * `ChemRelation.mm_globalMin_of_termwise` and
    `ChemRelation.mm_equilibrium_of_termwise`: the right global-minimum and
    equilibrium theorems in the relation's vocabulary;
  * `ChemRelation.result`: the bundled primary relation theorem.

  Non-empty concrete witness: `ChemRelation.Witness.witness_Result`
  (`ff = MM.Examples.ff2`, `x = MM.Examples.x2`, `U_sol = zeroPotential`,
  `U_agg = MM.bondEnergy ff2`, `C = Set.univ`, `E = 1/2`, `F_R = 0`), with
  numerical checks in `ChemRelation.Witness.witness_values` and
  `ChemRelation.Witness.witness_barriers` (both barriers equal `−1`, the
  minimized steric energy of the two-atom witness).
  Boundary/exclusion lemma: `ChemRelation.Witness.boundary_bridge_fails` shows
  that a negative aggregate confinement potential violates the bridge premise
  and breaks the pointwise order and domain inclusion.

  入口模块：TH-000252（聚集结构到可达构型约束）与 TH-000085（分子力学力场）的
  关系为 `conditionalComposition`（条件组合）：在显式桥前提
  `ChemRelation.bridgePremise U_sol U_agg`（`U_sol = 0`、`0 ≤ U_agg`）下，把左
  工件基础势 `F0` 取作右工位阻能 `MM.stericEnergy ff`（定义域
  `Q = MM.Pos ι`），把左工件的逐点势能排序、可达域包含与势垒单调性定理应用于
  MM 能量景观；右工件全局极小定理给出同时属于两个可达域的构型 `x`，消去势垒
  定理的有限性假设并把两个势垒值钉在 `V(x) - F_R`；平衡定理收入统一词汇。
  非空见证由 `ChemRelation.Witness.witness_Result` 给出，数值检验由
  `witness_values` 与 `witness_barriers` 给出；桥失效边界由
  `ChemRelation.Witness.boundary_bridge_fails` 给出。
-/
import Statements
