/-
  ChemRelation — entry module / 入口模块.

  关系：TH-000032（Kasha 规则，左端点，v3，`sub_2ea1981f55bf59d5148861d8`）↔
  TH-000103（二次谐波产生的相位匹配，右端点，v3，`sub_e1aa5cc317e3da144baede88`）。

  判定：**数学巧合（`mathematicalCoincidence`），`proved`**。两侧不可约观测量都是同一个
  「分数分解」模式的值 `value = ∑ scale·weight`（`scale ≥ 0`、`weight ∈ [0,1]`），
  两侧的主结果都是该模式的两个极值刻画在各自尺度/权重上的实例：
  * 左端点：Kasha 判据（分数 = 0 ⟺ 所有高能级辐射率为零）= 模式零值刻画；
    以及本关系新证明的 Kasha 饱和（分数 = 1 ⟺ 所有高能级无内转换通道）= 模式饱和刻画；
  * 右端点：失配包络有界（`shgIntensity_abs_le_mismatch`）= 模式尺度上界；
    以及本关系新证明的完整零点集与包络可达点（`ΔkL/2 = π/2`）；
  * 模式的两条假设（权重非负、尺度有限）在两侧都各自是本质的，见证分别是左端点自己的
    `counterexample_without_nonneg` 与 `Δk = 0` 处的无界性。

  **这不是化学蕴含 / 模型内等价 / 结果等价**：两个模型不共享任何物理参数或可观测量，
  「分数 = 0」在两侧的物理含义不同（Kasha 规则成立 vs 完全相位失配），因此该模式共享
  只是数学形式层面的巧合。详见 `report.json` 的 `result`、`candidate_space`、
  `limitations` 与 `not_established_candidates`。

  Relation: TH-000032 (Kasha Rule, left) ↔ TH-000103 (phase-matched SHG, right).
  Verdict: **mathematical coincidence, `proved`**.  Both irreducible observables are
  values of the same fractional-decomposition pattern
  `value = ∑ scale·weight` (`scale ≥ 0`, `weight ∈ [0,1]`), and each endpoint's
  central results are instances of the pattern's two extremal characterizations on
  its own scale/weight.  This is explicitly *not* a chemical implication, model
  equivalence, or result equivalence: the two models share no physical parameter or
  observable, and "fraction = 0" means different physics on the two sides.  See
  `report.json`.
-/
import Definitions
import Statements
import Proofs

namespace ChemRelation

end ChemRelation

/-! ### 公理审计 / Axiom audit

The artifact rests only on the three standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`.  There is no placeholder proof and no custom
foundational declaration. -/

#print axioms ChemRelation.Result
#print axioms ChemRelation.schema_core
#print axioms ChemRelation.pattern_bridge
#print axioms ChemRelation.scale_separation
#print axioms ChemRelation.kasha_zero_criterion
#print axioms ChemRelation.kasha_saturation
#print axioms ChemRelation.shg_amplitude_bound
#print axioms ChemRelation.shg_envelope_bound
#print axioms ChemRelation.shg_zero_set
#print axioms ChemRelation.shg_envelope_attained
#print axioms ChemRelation.schema_weight_nonneg_essential
#print axioms ChemRelation.schema_scale_finite_essential
#print axioms ChemRelation.witness_kasha_schema
#print axioms ChemRelation.witness_shg_schema
#print axioms ChemRelation.boundary_kasha_antiKasha
#print axioms ChemRelation.boundary_shg_matched_ne_zero
