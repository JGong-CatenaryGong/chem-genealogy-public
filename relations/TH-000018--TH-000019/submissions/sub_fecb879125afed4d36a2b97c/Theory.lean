/-
  ChemRelation — entry module.

  Relation: TH-000018 (Mixed Inhibition, `MIX`) ↔ TH-000019 (Noncompetitive
  Inhibition, `NCOMP`), both v3, both on kernel `kernel-1.0.0`
  (Lean 4.36.0 + Mathlib v4.36.0), both importing only
  `ChemLean.Kernel.Kinetics`.

  Verdict: **result equivalence, `proved`**, confined to the shared diagonal
  domain.  On the card positivity regime plus the bridge premise
  `DiagonalScope` (the right endpoint's own assumption A2, `α = β`) the two
  formalizations compute the same inhibited rate, agree that the apparent
  Michaelis constant stays `K`, and agree on the Michaelis–Menten
  reparametrization `V' = V/β`, `K' = K`.  Off the diagonal the two are
  strictly distinguishable: `ChemRelation.rate_eq_noncompetitive_iff` and
  `ChemRelation.apparentKm_eq_iff` prove that the equality locus is *exactly*
  `α = β`, so the right endpoint's card sentence is not a theorem of the left
  endpoint's general law outside its own scope restriction.

  This is deliberately *not* claimed as a model equivalence or as a theory-level
  equivalence: neither endpoint derives the rapid-equilibrium rate law from
  micro-kinetics (shared premise gap), the left endpoint's competitive /
  uncompetitive branches lie outside the right endpoint's scope, and neither
  endpoint's full result set contains the other's — the two directions are
  linked only by the two `transfer_*` theorems proved in `Statements.lean`.

  中文提要：关系判定为**结果等价**（`proved`），且仅限共享的对角定义域。在理论卡
  正性区域加桥前提 `DiagonalScope`（右端点自己的假设 A2，`α = β`）下，两侧形式化
  给出同一个被抑制速率、同一个表观 Michaelis 常数 `K` 与同一个 Michelis–Menten
  重参数化 `V'=V/β`、`K'=K`。离开对角域后两者严格可区分：
  `ChemRelation.rate_eq_noncompetitive_iff` 与 `ChemRelation.apparentKm_eq_iff`
  证明等号成立域**恰为** `α = β`，故右端点卡片语句在左端点一般律中超出其自身
  范围限制时不成立。本判定刻意不主张模型等价或理论级等价：两侧都未从微观动力学
  导出快速平衡速率律（共享前提缺口），左端点的竞争性/反竞争性分支在右端点范围
  之外，且两侧结果集互不包含，仅由 `Statements.lean` 中两个 `transfer_*` 定理
  双向连接。
-/
import Definitions
import Proofs
import Statements

namespace ChemRelation

end ChemRelation

/-! ### Axiom audit

The artifact must rest only on the three standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.rate_eq_noncompetitive_iff
#print axioms ChemRelation.apparentKm_eq_iff
#print axioms ChemRelation.offDiagonal_rate_ne
#print axioms ChemRelation.transfer_asymptote
#print axioms ChemRelation.transfer_strictMono
#print axioms ChemRelation.witness_matches_right_endpoint
#print axioms ChemRelation.boundary_concrete
