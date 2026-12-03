/-
  Theory TH-000024 — Bell–Evans–Polanyi Relation (Bell–Evans–Polanyi 关系)
  Proof aggregator and card-level corollaries.

  `Proofs.Algebra` contains the exact deviation identity, the window/endpoint
  equivalence, the square-root radius equivalence, sharpness of the radius, and window
  monotonicity. This module exposes that file as the single `Proofs` import used by
  `Statements`, and adds two card-level corollaries:

  * `windowConforms_zero` — every degenerate window `[0, 0]` conforms (the deviation
    vanishes at `x = 0`);
  * `not_windowConforms_of_radius_lt` — a half-width strictly larger than
    `2 sqrt(λ·tol)` violates the tolerance, the strict form of the main criterion.

  No new physical premise is introduced here; all positivity conditions remain
  explicit hypotheses.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Algebra

namespace BEP

/-- 退化窗口一致（中文）：当 `λ > 0`、`tol > 0` 时，退化区间 `[0, 0]` 满足容差；
在 `x = 0` 处 `E_a(0) = L(0)`，偏差为零。

Degenerate-window conformance: for `λ > 0` and `tol > 0`, the degenerate interval
`[0, 0]` satisfies the tolerance; at `x = 0`, `E_a(0) = L(0)` so the deviation
vanishes. -/
theorem windowConforms_zero {lam tol : ℝ} (hlam : 0 < lam) (htol : 0 < tol) :
    WindowConforms lam tol 0 :=
  windowConforms_mono (bepRadius_nonneg hlam htol) (windowConforms_at_radius hlam htol)

/-- 严格超半径失败（中文）：当 `λ > 0`、`tol > 0`、`w ≥ 0` 且
`2 sqrt(λ·tol) < w` 时，偏差在 `[−w, w]` 上不可能处处不超过 `tol`。

Strict over-radius failure: for `λ > 0`, `tol > 0`, `w ≥ 0` and
`2 sqrt(λ·tol) < w`, the deviation cannot be at most `tol` everywhere on
`[-w, w]`. -/
theorem not_windowConforms_of_radius_lt {lam tol w : ℝ} (hlam : 0 < lam)
    (htol : 0 < tol) (hw : 0 ≤ w) (h : bepRadius lam tol < w) :
    ¬ WindowConforms lam tol w := by
  intro hc
  exact absurd ((windowConforms_iff_radius hlam htol hw).mp hc) (not_le.mpr h)

end BEP
