/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，反竞争性抑制速率为 v=VS/(K+αS)，由混合抑制速率律取
  α=1 得到。表观最大速率 V/α 与表观 Michaelis 常数 K/α 都按同一因子 α 降低。
  该结论假设快速平衡单位点模型和理想反竞争行为，不覆盖部分抑制机制。

  Theory Card (statement_en):
  For positive V, K, S, and α, the uncompetitive rate is v = V S/(K+α S),
  obtained from the mixed-inhibition law with α=1. Both the apparent maximum
  velocity V/α and the apparent Michaelis constant K/α are reduced by the same
  factor α. The statement assumes the rapid-equilibrium single-site model and
  ideal uncompetitive behavior; it does not cover partial mechanisms.

  Module layout / 模块布局:
  * `Definitions` — the Michaelis–Menten form `mmRate`, the mixed-inhibition
    law `mixedRate`, the uncompetitive law `uncompetitiveRate`, the apparent
    parameters `apparentVmax` and `apparentKm`, the kernel `RateLaw` adapters,
    and the rapid-equilibrium single-site mechanism `RapidEquilibrium` with its
    derived constants, enzyme fractions and rate.
  * `Proofs.Basic` — the algebraic core: mixed-law specialization,
    apparent-parameter reparametrization, half-saturation at `K/α`, positivity,
    the strict upper bound `V/α`, monotonicity in `S`, strict decrease in `α`,
    the substrate asymptote `V/α`, and common-factor scaling.
  * `Proofs.Mechanism` — the rapid-equilibrium derivation: enzyme-fraction
    conservation, `rate = V_max S/(K_s + α S)` with `α = 1 + I/K_i`, lowered
    apparent parameters, and the asymptote `V_max/α`.
  * `Proofs.Examples` — concrete numeric witnesses, including a fully
    instantiated mechanism with `V_max = 12`, `K_s = 2`, `K_i = 4`, `I = 12`
    (hence `α = 4`) and rate `36/13` at `S = 6`.
  * `Proofs` — proof hub re-exporting the three proof modules.
  * `Statements` — the card-level statements: the primary conjunction
    `uncompetitive_inhibition_law`, the individual card clauses, the apparent-
    parameter comparison results, and the mechanism-level derivations.
  * `Theory` — this root module, importing `Statements`.

  Scope notes / 范围说明:
  * The card-facing theorems treat `α` as the card's primitive positive
    inhibition factor; the identification `α = 1 + I/K_i` is used only in the
    rapid-equilibrium mechanism results, where it is derived from the explicit
    structure fields.
  * "Both apparent parameters are reduced by the same factor α" is formalized
    as `V/α` and `K/α`, with equal ratio to `V` and `K`; strict lowering is a
    separate theorem under the chemical regime `α > 1`.
  * The card's non-coverage of partial mechanisms is a scope boundary, not a
    theorem hypothesis; it is recorded in `report.json` (`limitations`).  No
    additional physical bridge premise is introduced.
  * `report.json` records the rapid-equilibrium modelling assumptions
    (substrate binding, inhibitor binding only to ES, enzyme conservation,
    slow catalytic step) as conditional `premise_gaps`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.  The umbrella `Mathlib`
  module is deliberately avoided; only minimal tactic/topology modules are
  imported by the proof modules.
-/
import Statements
