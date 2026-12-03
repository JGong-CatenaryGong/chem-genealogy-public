/-
  Theory TH-000044 — Langmuir Adsorption Isotherm（Langmuir 吸附等温式）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): Under monolayer adsorption on equivalent independent sites
  without lateral interactions, equating adsorption and desorption rates
  k_a P(1-θ) = k_d θ with K = k_a/k_d > 0 and P ≥ 0 yields θ(P) = KP/(1+KP). Then
  0 ≤ θ(P) < 1, θ is strictly increasing on P ≥ 0, θ(P)/P → K as P → 0⁺,
  lim_{P→∞} θ(P) = 1, and for P > 0 the linearized relation P/θ = 1/K + P holds.

  理论卡（statement_zh）：在等价独立位点、无横向相互作用的单分子层吸附假设下，由吸附与
  脱附动态平衡 k_a P(1-θ) = k_d θ（K = k_a/k_d > 0，P ≥ 0）推出 θ(P) = KP/(1+KP)。由此有
  0 ≤ θ(P) < 1、θ 关于 P ≥ 0 严格递增、低压极限 θ(P)/P → K、高压饱和极限
  lim_{P→∞} θ(P) = 1，且 P > 0 时满足线性化关系 P/θ = 1/K + P。

  Module layout / 模块布局：
  * `Definitions` — the coverage `Langmuir.theta K P = K·P / (1 + K·P)`; the other card
    quantities (k_a, k_d, K, P, θ) are plain real variables.
  * `Proofs.Derivation` — solving the kinetic balance: `0 < K = k_a / k_d` forces
    k_d ≠ 0; the balance k_a·P·(1-θ) = k_d·θ is equivalent to K·P·(1-θ) = θ, hence
    θ = K·P/(1+K·P); non-vacuity (θ(P) satisfies the balance) and uniqueness.
  * `Proofs.Properties` — 0 ≤ θ(P) < 1 and strict monotonicity on [0, ∞).
  * `Proofs.Limits` — θ(P)/P → K as P → 0⁺, lim_{P→∞} θ(P) = 1, P/θ = 1/K + P (P > 0).
  * `Proofs.Checks` — numeric non-triviality checks and necessity of K > 0.
  * `Proofs` — aggregator of the proof modules.
  * `Statements` — the primary theorem `Langmuir.langmuir_isotherm` (the full card sentence),
    its consequence block, the instantiation on the kernel structure
    `ChemLean.Kernel.PreEquilibriumApprox`, and a concrete witness.

  Scope notes / 范围说明：only hypotheses written on the card are used (`0 < K`,
  `K = k_a / k_d`, `0 ≤ P`, the balance equation); no additional physical bridge premise is
  introduced, so `report.json.premise_gaps` is empty. The physical picture behind the rate
  expressions (monolayer, equivalent independent sites, no lateral interactions) is carried by
  the balance hypothesis itself and is not re-derived.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task
  payload. The only import outside the package is `ChemLean.Kernel.Kinetics`; the artifact does
  not import the umbrella `Mathlib` module.
-/
import Statements
