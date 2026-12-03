/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Algebraic proof module / 代数证明模块.

  Elementary real-algebra and real-power facts behind the Hill equation:

  * `denom_pos` — the denominator `K^n + L^n` is positive on the physical
    domain `K > 0`, `L ≥ 0` (so `Real.rpow_pos_of_pos` for `K^n` and
    `Real.rpow_nonneg` for `L^n`);
  * `boundFraction_nonneg`, `boundFraction_lt_one` — the two halves of
    `0 ≤ θ < 1` (the strict upper bound comes from `L^n < K^n + L^n`);
  * `one_sub_boundFraction`, `boundFraction_add_freeFraction` — the
    complement identity `1 − θ = K_d^n/(K_d^n + [L]^n)`;
  * `hillRatio_eq` — the odds identity `θ/(1−θ) = [L]^n/K_d^n`, the
    algebraic core of the Hill-plot linearization.

  All hypotheses are explicit; no physical premise is hidden in these
  lemmas.  No kernel declaration is reused because kernel-1.0.0 has no
  ligand-binding interface.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hill

/-- On the physical domain `0 < K`, `0 ≤ L`, the denominator
    `K_d^n + [L]^n` is strictly positive.

    在物理适用域 `0 < K`、`0 ≤ L` 上，分母 `K_d^n + [L]^n` 严格为正。 -/
lemma denom_pos {K n : ℝ} (hK : 0 < K) (hL : 0 ≤ L) : 0 < K ^ n + L ^ n := by
  have h1 : 0 < K ^ n := Real.rpow_pos_of_pos hK n
  have h2 : 0 ≤ L ^ n := Real.rpow_nonneg hL n
  linarith

/-- The bound fraction is nonnegative for `0 < K` and `0 ≤ L`.

    当 `0 < K` 且 `0 ≤ L` 时，结合分数非负。 -/
lemma boundFraction_nonneg {K n : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    0 ≤ boundFraction K n L := by
  have hden : 0 < K ^ n + L ^ n := denom_pos hK hL
  have hnum : 0 ≤ L ^ n := Real.rpow_nonneg hL n
  exact div_nonneg hnum hden.le

/-- The bound fraction is strictly below `1` for `0 < K` and `0 ≤ L`
    (the numerator is strictly smaller than the denominator because
    `K_d^n > 0`).

    当 `0 < K` 且 `0 ≤ L` 时，结合分数严格小于 `1`（因为 `K_d^n > 0`，
    分子严格小于分母）。 -/
lemma boundFraction_lt_one {K n : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    boundFraction K n L < 1 := by
  have hden : 0 < K ^ n + L ^ n := denom_pos hK hL
  have hKn : 0 < K ^ n := Real.rpow_pos_of_pos hK n
  unfold boundFraction
  rw [div_lt_one hden]
  linarith

/-- Complement identity: on the physical domain, `1 − θ([L])` equals the
    free fraction `K_d^n/(K_d^n + [L]^n)`.

    补集恒等式：在物理适用域上，`1 − θ([L])` 等于游离分数
    `K_d^n/(K_d^n + [L]^n)`。 -/
lemma one_sub_boundFraction {K n L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    1 - boundFraction K n L = freeFraction K n L := by
  have hden : 0 < K ^ n + L ^ n := denom_pos hK hL
  unfold boundFraction freeFraction
  field_simp [hden.ne']
  ring

/-- The bound and free fractions sum to `1` on the physical domain.

    在物理适用域上，结合分数与游离分数之和为 `1`。 -/
lemma boundFraction_add_freeFraction {K n L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    boundFraction K n L + freeFraction K n L = 1 := by
  have hden : 0 < K ^ n + L ^ n := denom_pos hK hL
  unfold boundFraction freeFraction
  field_simp [hden.ne']
  ring

/-- Odds identity: on the physical domain, the Hill ratio satisfies
    `θ/(1−θ) = [L]^n/K_d^n`.  This is the algebraic content of the
    Hill-plot linearization.

    Hill 比恒等式：在物理适用域上，`θ/(1−θ) = [L]^n/K_d^n`；这是 Hill 图
    线性化关系的代数内容。 -/
lemma hillRatio_eq {K n L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    hillRatio K n L = L ^ n / K ^ n := by
  have hden : 0 < K ^ n + L ^ n := denom_pos hK hL
  have hKn : K ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hK n)
  unfold hillRatio boundFraction
  field_simp [hden.ne', hKn]
  ring

end Hill
