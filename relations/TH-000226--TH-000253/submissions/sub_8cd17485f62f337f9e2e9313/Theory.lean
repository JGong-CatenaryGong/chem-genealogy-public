/-
Entry module for the TH-000226 ↔ TH-000253 relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000226 v1 (NEVPT2
  Dyall-Hamiltonian Nonzero-Denominator Condition).
* `Proofs/RightInterface.lean` — read-only copy of TH-000253 v1 (Nonadiabatic
  Crossing and Funnel Dynamics).
* `Definitions.lean` — candidate-space and bridge vocabulary: the product
  candidate space `JointDatum`, dimension records for the `V²/Δ` shape
  analogy, the singleton NEVPT2 summand `termEnergy`, and the candidate bridge
  predicates `TermEqualsGamma`, `ExcitationAsSweepRate`.
* `Statements.lean` — the individual relation statements, the three exclusion
  lemmas, the boundary points, the concrete joint witness, and the bundled
  main declaration `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries and the `#print axioms` audit trail.

Summary of the finding: within the product candidate space the two accepted
theories are jointly satisfiable (concrete witness: left denominator `−1`,
right Landau–Zener exponent `2π`), but the natural candidate bridges are
excluded — a NEVPT2 second-order summand is `≤ 0` while `γ > 0` and has
dimension `energy` while `γ` is dimensionless; the static NEVPT2 excitation
energy has zero time derivative and cannot be the sweep rate `α`; `E₀ − E_μ^(0)`
(dimension `energy`) cannot be identified with `ħ|α|` (dimension `energy²`).
No implication, equivalence, composition, limit or coincidence relation is
established; `report.json` records `status = not_established` relative to the
enumerated candidate space.

本包给出 TH-000226（NEVPT2 Dyall Hamilton 量非零分母条件）与 TH-000253
（非绝热穿越与漏斗动力学）的关系研究：乘积候选空间联合可满足且给出具体见证；
三条候选桥（二阶项 ↔ LZ 指数、静态激发能 ↔ 扫描速率、`V²/Δ` 形状 ↔ 量纲）
被排除；未建立任何实质关系（`not_established`，相对于所声明候选空间）。
-/
import Proofs