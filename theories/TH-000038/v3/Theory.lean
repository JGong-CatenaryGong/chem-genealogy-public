/-
  Theory TH-000038 — Stern–Volmer Quenching (Stern–Volmer 猝灭理论)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh): 对动态猝灭模型，设本征衰变率 k₀ ≠ 0、猝灭
  速率常数 k_q，则在猝灭剂浓度 q 下总衰变率为 k₀ + k_q q，因此
  I₀/I = (k₀ + k_q q)/k₀ = 1 + K_SV q，其中 K_SV = k_q/k₀。图像是截距为 1、
  斜率为 K_SV 的直线。该陈述假设纯动态猝灭和单一荧光团群体，不描述静态
  猝灭或可及/不可及荧光团混合体系。

  Theory Card (statement_en): For a dynamic quenching model with intrinsic
  decay rate k₀ ≠ 0 and quenching rate constant k_q, the total decay rate at
  quencher concentration q is k₀ + k_q q, so I₀/I = (k₀ + k_q q)/k₀
  = 1 + K_SV q with K_SV = k_q/k₀. The plot is therefore a straight line
  with intercept 1 and slope K_SV. The statement assumes purely dynamic
  quenching and a single fluorophore population; it does not describe static
  quenching or mixtures of accessible and inaccessible fluorophores.

  Module layout / 模块结构:
  * `Definitions` — `totalDecayRate`, `sternVolmerConstant`,
    `sternVolmerRatio`, `intrinsicLifetime`, `quenchedLifetime`,
    `lifetimeRatio`, `sternVolmerConvention`, and the kernel-reuse
    `sternVolmerResponse` (an `AffineResponse` with slope K_SV, intercept 1);
  * `Proofs.Algebra` — the real algebra: the core identity, the affine
    response form, intercept 1, two-point slope K_SV, the lifetime reading,
    positivity/monotonicity under explicit sign hypotheses, and a
    counterexample showing `k0 ≠ 0` is necessary under Lean's total
    division convention;
  * `Proofs` — aggregates the algebraic proof module;
  * `Statements` — the card-level theorems
    `sternVolmer_ratio_eq` (primary), `sternVolmer_ratio_eq_response`,
    `sternVolmer_intercept`, `sternVolmer_two_point_slope`,
    `sternVolmer_lifetime_ratio_eq`, `sternVolmer_ratio_gt_one`,
    `sternVolmer_ratio_strictMono`, plus concrete rational witnesses in
    `SternVolmer.Examples`.

  Scope notes / 范围说明: the card's model class is purely dynamic quenching
  of a single fluorophore population. Static quenching and mixtures of
  accessible and inaccessible fluorophores are outside the statement and
  are not formalized. `sternVolmerRatio` is the card's model ratio
  `(k0 + kq q)/k0`; identifying it with a measured steady-state intensity
  ratio is the dynamic-quenching model assumption recorded in
  `report.json.premise_gaps`, not a hidden hypothesis. The only premise of
  the main identity is `k0 ≠ 0`, exactly as in the card.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The artifact imports the kernel module `ChemLean.Kernel.Response` and
  deliberately avoids the umbrella `Mathlib` module.
-/
import Statements
