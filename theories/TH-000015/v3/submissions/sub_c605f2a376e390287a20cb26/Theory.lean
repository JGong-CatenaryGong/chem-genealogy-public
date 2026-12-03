/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，竞争性抑制速率为 v=VS/(αK+S)。这是混合抑制速率律
  v=VS/(αK+βS) 在 β=1 时的特例，因此表观 Michaelis 常数为 αK，最大速率仍为 V。
  该结论以单底物、快速平衡 Michaelis–Menten 机制和竞争性抑制剂为前提，
  不覆盖协同或别构动力学。

  Theory Card (statement_en):
  For positive V, K, S, and α, the competitive-inhibition rate is
  v = V S/(α K + S). This is the mixed-inhibition law v = V S/(α K + β S)
  with β=1. Consequently the apparent Michaelis constant is αK and the
  maximum velocity remains V. The statement is conditional on the
  rapid-equilibrium Michaelis-Menten mechanism with a single substrate and a
  competitive inhibitor; it does not cover cooperative or allosteric kinetics.

  Module layout / 模块布局:
  * `Definitions` — the Michaelis–Menten form `mmRate`, the mixed-inhibition
    law `mixedRate`, the competitive-inhibition law `competitiveRate`
    (`β = 1`), the apparent parameters `apparentVmax` and `apparentKm`, the
    rapid-equilibrium factor `alphaOfInhibitor`, the kernel `RateLaw`
    adapters, and the rapid-equilibrium single-site mechanism `RapidEquilibrium`
    with its derived constants, enzyme fractions and rate.
  * `Proofs.Basic` — the algebraic core: apparent-parameter reparametrization,
    the `β = 1` specialization, half-saturation at `αK`, positivity, the strict
    upper bound `V`, monotonicity in `S`, strict decrease in `α`, and the
    substrate asymptote `V`.
  * `Proofs.Mechanism` — the rapid-equilibrium derivation: enzyme-fraction
    conservation, `rate = V_max S/(α K_s + S)` with `α = 1 + I/K_i`, the raised
    apparent Michaelis constant, and the unchanged asymptote `V_max`.
  * `Proofs.Examples` — concrete numeric witnesses, including a fully
    instantiated mechanism with `V_max = 12`, `K_s = 2`, `K_i = 4`, `I = 12`
    (hence `α = 4`) and rate `36/7` at `S = 6`.
  * `Proofs` — proof hub re-exporting the three proof modules.
  * `Statements` — the card-level statements: the primary conjunction
    `competitive_inhibition_law`, the individual card clauses, the
    inhibitor-comparison results, and the mechanism-level derivations.
  * `Theory` — this root module, importing `Statements`.

  Scope notes / 范围说明:
  * The card-facing theorems treat `α` as the card's primitive positive
    inhibition factor; the identification `α = 1 + I/K_i` is used only in the
    rapid-equilibrium mechanism results, where it is derived from the explicit
    structure fields.
  * "The maximum velocity remains V" is formalized as: the rate is strictly
    below `V` at every finite positive `S`, and tends to `V` as `S → ∞`.
    `V` is therefore the substrate asymptote (supremum), not an attained
    maximum at finite substrate.
  * The card's non-coverage of cooperative and allosteric kinetics is a scope
    boundary, not a theorem hypothesis; it is recorded in `report.json`
    (`limitations`).  No additional physical bridge premise is introduced.
  * `report.json` records the rapid-equilibrium single-site modelling
    assumptions (binding equilibria, enzyme conservation, absence of a ternary
    ESI complex, slow catalytic step) as conditional `premise_gaps`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.  The umbrella `Mathlib`
  module is deliberately avoided; only minimal tactic/topology modules are
  imported by the proof modules.
-/
import Statements
