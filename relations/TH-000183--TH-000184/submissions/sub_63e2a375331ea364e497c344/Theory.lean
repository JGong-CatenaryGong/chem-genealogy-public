import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（conditionalComposition）：Lindemann 稳态给出产物速率 `v = k_uni([M])[A]`（`k_uni>0`），" ++
  "若把碰撞伙伴浓度 `[M]>0` 视为固定，则物种 A 的消耗 `d[A]/dt = −v` 正是速率常数 " ++
  "`k := k_uni([M])` 的一阶速率律，于是左端 FIRSTORDER 的结论全部适用：`lindConc = C₀e^{−kt}` " ++
  "是其解（`consumption_ode`），任何满足 `f' = −v(f,[M])`、`f(0)=C₀` 的解都等于该指数" ++
  "（`lindemann_unique`），半衰期 `ln 2 / k_uni([M])` 与浓度无关且从任意时刻起半衰" ++
  "（`halfLife_shift`）。随 `[M] → ∞`，`k_uni([M]) → k∞ = k₁k₂/k₋₁`，半衰期趋于常数 " ++
  "`ln 2 / k∞`（`halfLife_limit`），且有限 `[M]` 时 `k_uni([M]) < k∞` 严格（`rate_lt_highPressure`）。" ++
  "但 `k_uni` 随 `[M]` 严格递增并非时间无关常数（`rate_not_constant`），故一阶律只在固定 `[M]`（假一阶）" ++
  "或高压极限下成立。 / Relation (conditionalComposition): the Lindemann steady state gives the " ++
  "product rate `v = k_uni([M])[A]` (`k_uni>0`); with the collision-partner concentration `[M]>0` " ++
  "held fixed, the depletion `d[A]/dt = −v` is exactly the first-order law with rate constant " ++
  "`k := k_uni([M])`, so all left FIRSTORDER conclusions apply: `lindConc = C₀e^{−kt}` solves it " ++
  "(`consumption_ode`), every solution of `f' = −v(f,[M])` with `f(0)=C₀` equals that exponential " ++
  "(`lindemann_unique`), the half-life `ln 2 / k_uni([M])` is concentration-independent and halves " ++
  "the reactant from any start time (`halfLife_shift`). As `[M] → ∞`, `k_uni([M]) → k∞ = k₁k₂/k₋₁` " ++
  "and the half-life tends to `ln 2 / k∞` (`halfLife_limit`), with `k_uni([M]) < k∞` strictly at " ++
  "finite `[M]` (`rate_lt_highPressure`). But `k_uni` is strictly increasing in `[M]` and not a " ++
  "time-independent constant (`rate_not_constant`), so the first-order law holds only at fixed " ++
  "`[M]` (pseudo-first-order) or in the high-pressure limit."

end ChemRelation
