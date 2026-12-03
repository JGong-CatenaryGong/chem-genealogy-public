/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Monotonicity proof module / 单调性证明模块.

  The strict monotonicity of the Hill bound fraction on `[0, ∞)` is a
  two-step real-analysis argument:

  * `Real.rpow_lt_rpow` shows that `[L] ↦ [L]^n` is strictly increasing on
    `[0, ∞)` for `n > 0` (including the endpoint `0^n = 0`);
  * the map `u ↦ u/(K_d^n + u)` with `K_d^n > 0` is strictly increasing
    on the range of that power map, because
    `u/(D+u) = 1 − D/(D+u)` and `D/(D+u)` strictly decreases in `u`.
    In Lean this is the cross-multiplication step `div_lt_div_iff₀`
    followed by `nlinarith`.

  No kernel declaration is reused (kernel-1.0.0 has no binding interface).
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hill

/-- Strict monotonicity of the Hill bound fraction in the ligand
    concentration: for `0 < K`, `0 < n` and `0 ≤ a < b`, one has
    `θ(a) < θ(b)`.

    The proof combines strict monotonicity of the real power
    `Real.rpow_lt_rpow` with strict monotonicity of `u ↦ u/(K_d^n + u)`
    (cross-multiplication with positive denominators, then `nlinarith`).

    Hill 结合分数关于配体浓度严格递增：当 `0 < K`、`0 < n` 且
    `0 ≤ a < b` 时，`θ(a) < θ(b)`。 -/
lemma boundFraction_lt_of_lt {K n : ℝ} (hK : 0 < K) (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    boundFraction K n a < boundFraction K n b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hKn : 0 < K ^ n := Real.rpow_pos_of_pos hK n
  have hua : 0 ≤ a ^ n := Real.rpow_nonneg ha n
  have hub : 0 < b ^ n := Real.rpow_pos_of_pos hb n
  have huv : a ^ n < b ^ n := Real.rpow_lt_rpow ha hab hn
  have hda : 0 < K ^ n + a ^ n := by linarith
  have hdb : 0 < K ^ n + b ^ n := by linarith
  unfold boundFraction
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith [mul_lt_mul_of_pos_right huv hKn]

end Hill
