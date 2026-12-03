/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Proof aggregator / 证明聚合模块.

  `Proofs.Algebra` contains the real-algebra facts (positivity of the
  denominator, the bounds `0 ≤ θ < 1`, the complement identity
  `1 − θ = K_d^n/(K_d^n+[L]^n)`, and the odds identity
  `θ/(1−θ) = [L]^n/K_d^n`).  `Proofs.Monotonicity` contains the strict
  monotonicity lemma obtained from `Real.rpow_lt_rpow` plus the
  cross-multiplication argument.  The card-level theorems are stated and
  proved in `Statements.lean`.

  该模块仅聚合代数与单调性证明模块；卡片级定理在 `Statements.lean` 中。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Algebra
import Proofs.Monotonicity
