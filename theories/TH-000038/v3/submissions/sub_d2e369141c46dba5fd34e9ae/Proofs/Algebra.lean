/-
  Theory TH-000038 — Stern–Volmer Quenching (Stern–Volmer 猝灭理论)
  Algebraic proof module / 代数证明模块.

  This module contains the real algebra behind the Stern–Volmer relation.
  Nothing here is a physical bridge premise: every statement follows from
  the definitions in `Definitions.lean` and the explicit hypotheses
  `k0 ≠ 0` (and, for the lifetime reading, `totalDecayRate ≠ 0`), which are
  exactly the conditions under which the displayed quotients are the
  card's ratios.  The physical interpretation of `sternVolmerRatio` as a
  measured steady-state intensity ratio is a model assumption documented
  in `report.json.premise_gaps`.

  Main algebraic steps / 主要代数步骤:
  * `ratio_eq_one_add` — the core identity
    `(k0 + kq q)/k0 = 1 + (kq/k0) q` for `k0 ≠ 0`;
  * `ratio_eq_response` — the same identity as the shared kernel
    `AffineResponse` evaluated at `q`;
  * `ratio_zero`, `two_point_slope_eq` — intercept 1 and two-point slope
    `K_SV`, i.e. the Stern–Volmer line;
  * `lifetimeRatio_eq_ratio` — the lifetime reading `τ0/τ` agrees with the
    intensity reading;
  * `ratio_gt_one_of_pos`, `ratio_strictMono_of_pos` — direction and
    monotonicity of quenching when the rate constants and q are positive;
  * `k0_zero_counterexample` — the `k0 ≠ 0` hypothesis is not vacuous.
-/
import Definitions

namespace SternVolmer

open ChemLean.Kernel

noncomputable section

/-! ## The core Stern–Volmer identity -/

/-- 核心恒等式（中文）：当 `k0 ≠ 0` 时，
`(k0 + kq * q)/k0 = 1 + (kq/k0) * q`。

Core identity: for `k0 ≠ 0`,
`(k0 + kq * q)/k0 = 1 + (kq/k0) * q`. -/
theorem ratio_eq_one_add (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q := by
  unfold sternVolmerRatio totalDecayRate sternVolmerConstant
  field_simp [hk0]

/-- 与共享核仿射响应的对应（中文）：Stern–Volmer 比值等于
`sternVolmerResponse k0 kq` 在 `q` 处的响应值。

Agreement with the shared kernel affine response: the Stern–Volmer ratio
equals `(sternVolmerResponse k0 kq).response q`. -/
theorem ratio_eq_response (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q := by
  rw [ratio_eq_one_add k0 kq q hk0]
  unfold sternVolmerResponse AffineResponse.response
  ring

/-- 截距（中文）：`q = 0` 处 `I0/I = 1`。

Intercept: at `q = 0`, `I0/I = 1`. -/
theorem ratio_zero (k0 kq : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq 0 = 1 := by
  rw [ratio_eq_one_add k0 kq 0 hk0]
  ring

/-- 两点斜率（中文）：对任意两个不同猝灭剂浓度 `q1 ≠ q2`，
比值差商等于 `K_SV`。该结论复用核中的
`ChemLean.Kernel.AffineResponse.two_point_slope`。

Two-point slope: for any two distinct quencher concentrations `q1 ≠ q2`,
the difference quotient of the ratio equals `K_SV`. The proof reuses the
kernel lemma `ChemLean.Kernel.AffineResponse.two_point_slope`. -/
theorem two_point_slope_eq (k0 kq : ℝ) (hk0 : k0 ≠ 0) {q1 q2 : ℝ}
    (h : q1 ≠ q2) :
    (sternVolmerRatio k0 kq q2 - sternVolmerRatio k0 kq q1) / (q2 - q1)
      = sternVolmerConstant k0 kq := by
  rw [ratio_eq_response k0 kq q2 hk0, ratio_eq_response k0 kq q1 hk0]
  exact AffineResponse.two_point_slope (sternVolmerResponse k0 kq) h

/-- 相对本征值的超出量（中文）：`I0/I - 1 = K_SV * q`。

Excess over the intrinsic value: `I0/I - 1 = K_SV * q`. -/
theorem ratio_sub_one_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q - 1 = sternVolmerConstant k0 kq * q := by
  rw [ratio_eq_one_add k0 kq q hk0]
  ring

/-! ## Lifetime reading -/

/-- 寿命读数（中文）：当 `k0 ≠ 0` 且总衰变率 `k0 + kq*q ≠ 0` 时，
`τ0/τ(q) = (k0 + kq*q)/k0 = I0/I`。

Lifetime reading: when `k0 ≠ 0` and the total decay rate
`k0 + kq*q ≠ 0`, `τ0/τ(q) = (k0 + kq*q)/k0 = I0/I`. -/
theorem lifetimeRatio_eq_ratio (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = sternVolmerRatio k0 kq q := by
  unfold lifetimeRatio intrinsicLifetime quenchedLifetime sternVolmerRatio
  field_simp [hk0, hq]

/-- 寿命形式的 Stern–Volmer 关系（中文）：在同样条件下，
`τ0/τ(q) = 1 + K_SV * q`。

Lifetime form of the Stern–Volmer relation: under the same hypotheses,
`τ0/τ(q) = 1 + K_SV * q`. -/
theorem lifetimeRatio_eq_one_add (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q := by
  rw [lifetimeRatio_eq_ratio k0 kq q hk0 hq, ratio_eq_one_add k0 kq q hk0]

/-! ## Direction and monotonicity under explicit positivity -/

/-- 猝灭方向（中文）：若 `k0 > 0`、`kq > 0` 且 `q > 0`，则
`I0/I > 1`，即荧光强度相对于无猝灭剂时下降。

Quenching direction: if `k0 > 0`, `kq > 0` and `q > 0`, then
`I0/I > 1`, i.e. the fluorescence intensity is decreased relative to the
quencher-free value. -/
theorem ratio_gt_one_of_pos (k0 kq q : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq)
    (hq : 0 < q) :
    1 < sternVolmerRatio k0 kq q := by
  rw [ratio_eq_one_add k0 kq q (ne_of_gt hk0)]
  have hpos : 0 < sternVolmerConstant k0 kq * q :=
    mul_pos (div_pos hkq hk0) hq
  linarith

/-- 单调性（中文）：若 `k0 > 0` 且 `kq > 0`，则 `I0/I` 关于 `q`
严格递增，即猝灭剂浓度越高、强度比越大。

Monotonicity: if `k0 > 0` and `kq > 0`, then `I0/I` is strictly
increasing in `q`, i.e. a higher quencher concentration gives a larger
intensity ratio. -/
theorem ratio_strictMono_of_pos (k0 kq : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq) :
    StrictMono (fun q => sternVolmerRatio k0 kq q) := by
  intro q1 q2 h12
  change sternVolmerRatio k0 kq q1 < sternVolmerRatio k0 kq q2
  rw [ratio_eq_one_add k0 kq q1 (ne_of_gt hk0),
    ratio_eq_one_add k0 kq q2 (ne_of_gt hk0)]
  have hpos : 0 < sternVolmerConstant k0 kq := div_pos hkq hk0
  have hmul : sternVolmerConstant k0 kq * q1 < sternVolmerConstant k0 kq * q2 :=
    mul_lt_mul_of_pos_left h12 hpos
  linarith

/-! ## The nonzero-denominator hypothesis is not vacuous -/

/-- 必要性反例（中文）：当 `k0 = 0` 时，`kq/k0` 与 `(k0+kq q)/k0`
在 Lean 的除零约定下退化为 0，恒等式不成立。因此主定理的
`k0 ≠ 0` 前提是实质假设，而非纯定义展开。

Necessity counterexample: at `k0 = 0`, both `kq/k0` and
`(k0 + kq q)/k0` degenerate to 0 under Lean's division-by-zero convention,
and the identity fails. Hence the `k0 ≠ 0` hypothesis of the main theorem
is a substantive assumption, not a definitional artefact. -/
theorem k0_zero_counterexample :
    sternVolmerRatio 0 1 1 ≠ 1 + sternVolmerConstant 0 1 * 1 := by
  norm_num [sternVolmerRatio, totalDecayRate, sternVolmerConstant]

end

end SternVolmer
