import Definitions
import Proofs
import Statements

/-!
# Noncompetitive Inhibition (NCOMP, TH-000019, v3)

Entry module of the artifact. Reexports the definitions (`NCOMP.mmRate`,
`NCOMP.mixedRate`, `NCOMP.noncompetitiveRate`, `NCOMP.apparentVmax`,
`NCOMP.apparentKm`, kernel `RateLaw` adapters) and the card statements
(`NCOMP.noncompetitive_rate_of_mixed_diagonal` as the primary declaration).

Theory card (statement): for positive `V, K, S, α`, the pure noncompetitive
rate is `v = (V/α) · S/(K+S)`, obtained from the mixed-inhibition law
`v = V · S/(αK + βS)` by taking `α = β`; the apparent Michaelis constant
remains `K` and the apparent maximum velocity becomes `V/α`. The statement
assumes the rapid-equilibrium single-site model and ideal noncompetitive
behavior; partial or mixed mechanisms are out of scope
(see `NCOMP.Examples.offDiagonal_ne` for the boundary witness).

Scope notes:
* `0 < V, K, S, α` is the card's declared regime and is carried as explicit
  hypotheses of every card statement.
* The rapid-equilibrium single-site model enters only through the card-given
  parametrized mixed-inhibition law; no microscopic derivation is claimed.
* No unit conversion is performed: `V` is in mol/(L·s), `K, S` in mol/L,
  `α, β` dimensionless, in one coherent unit system.
* Every proof is complete: the artifact contains no incomplete-proof
  placeholders, no locally postulated principles, and no evaluation-shortcut
  constructs; the audit below confirms it rests only on the three standard
  Lean logical foundations `propext`, `Classical.choice`, `Quot.sound`.

中文提要：本工件的入口模块。非竞争性抑制（TH-000019, v3）：对正的
`V, K, S, α`，纯非竞争速率为 `v = (V/α)S/(K+S)`，由混合抑制速率律
`v = V·S/(αK+βS)` 取 `α = β` 得到；表观 Michaelis 常数仍为 `K`，表观最大
速率变为 `V/α`。陈述假设快速平衡单位点模型与理想非竞争行为，不覆盖部分
抑制或混合机制（边界见证见 `NCOMP.Examples.offDiagonal_ne`）。所有证明
完整闭合：工件不含未完成证明占位符、不局部公设任何原理、不使用非安全
求值构造；下方审计确认其仅依赖三个标准逻辑基础
`propext`、`Classical.choice`、`Quot.sound`。
-/

namespace NCOMP

end NCOMP

/-! Axiom audit: the artifact must rest only on the three standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms NCOMP.noncompetitive_rate_of_mixed_diagonal
#print axioms NCOMP.mixed_diagonal_apparent_mm
#print axioms NCOMP.noncompetitive_apparent_parameters
#print axioms NCOMP.noncompetitive_half_saturation
#print axioms NCOMP.noncompetitive_asymptote
#print axioms NCOMP.inhibited_rate_lt_uninhibited
#print axioms NCOMP.mmRate_tendsto
#print axioms NCOMP.mixedRate_eq_mmRate
