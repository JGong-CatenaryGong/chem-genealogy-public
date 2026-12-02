/-
  Theory TH-000038 — Stern–Volmer Quenching (Stern–Volmer 猝灭理论)
  Statements module / 定理陈述模块.

  Theory Card (statement_en): For a dynamic quenching model with intrinsic
  decay rate k₀ ≠ 0 and quenching rate constant k_q, the total decay rate at
  quencher concentration q is k₀ + k_q q, so I₀/I = (k₀ + k_q q)/k₀
  = 1 + K_SV q with K_SV = k_q/k₀. The plot is therefore a straight line
  with intercept 1 and slope K_SV. The statement assumes purely dynamic
  quenching and a single fluorophore population; it does not describe static
  quenching or mixtures of accessible and inaccessible fluorophores.

  Theory Card (statement_zh): 对动态猝灭模型，设本征衰变率 k₀ ≠ 0、猝灭
  速率常数 k_q，则在猝灭剂浓度 q 下总衰变率为 k₀ + k_q q，因此
  I₀/I = (k₀ + k_q q)/k₀ = 1 + K_SV q，其中 K_SV = k_q/k₀。图像是截距为 1、
  斜率为 K_SV 的直线。该陈述假设纯动态猝灭和单一荧光团群体，不描述静态
  猝灭或可及/不可及荧光团混合体系。

  The primary declaration is `SternVolmer.sternVolmer_ratio_eq`: for
  `k0 ≠ 0`, `sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q`.
  Its hypotheses are exactly the card's `k0 ≠ 0`; no further premise is
  hidden. The quantity `sternVolmerRatio` is the card's model ratio
  `(k0 + kq q)/k0`, not a separately postulated measured intensity.
-/
import Proofs

namespace SternVolmer

open ChemLean.Kernel

noncomputable section

/-! ## Primary card statement -/

/-- 主定理（中文）：在动态猝灭模型中，设本征衰变率 `k0 ≠ 0`、猝灭速率
常数 `kq`，则在猝灭剂浓度 `q` 下
`I0/I = (k0 + kq*q)/k0 = 1 + K_SV*q`，其中 `K_SV = kq/k0`。

Primary theorem: in the dynamic quenching model with intrinsic decay rate
`k0 ≠ 0` and quenching rate constant `kq`, at quencher concentration `q`,
`I0/I = (k0 + kq*q)/k0 = 1 + K_SV*q` with `K_SV = kq/k0`. -/
theorem sternVolmer_ratio_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q :=
  ratio_eq_one_add k0 kq q hk0

/-- 仿射/直线形式（中文）：`I0/I` 作为 `q` 的函数等于共享核仿射响应
`sternVolmerResponse k0 kq` 在 `q` 处的值，即直线 `q ↦ K_SV*q + 1`。

Affine/line form: as a function of `q`, `I0/I` equals the shared kernel
affine response `sternVolmerResponse k0 kq` evaluated at `q`, i.e. the line
`q ↦ K_SV*q + 1`. -/
theorem sternVolmer_ratio_eq_response (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q :=
  ratio_eq_response k0 kq q hk0

/-- 截距为 1（中文）：无猝灭剂时 `I0/I = 1`。

Intercept equals 1: with no quencher, `I0/I = 1`. -/
theorem sternVolmer_intercept (k0 kq : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq 0 = 1 :=
  ratio_zero k0 kq hk0

/-- 斜率为 `K_SV`（中文）：对任意两个不同猝灭剂浓度，Stern–Volmer
图像的差商等于 `K_SV = kq/k0`。

Slope equals `K_SV`: for any two distinct quencher concentrations, the
difference quotient of the Stern–Volmer plot equals `K_SV = kq/k0`. -/
theorem sternVolmer_two_point_slope (k0 kq : ℝ) (hk0 : k0 ≠ 0)
    {q1 q2 : ℝ} (h : q1 ≠ q2) :
    (sternVolmerRatio k0 kq q2 - sternVolmerRatio k0 kq q1) / (q2 - q1)
      = sternVolmerConstant k0 kq :=
  two_point_slope_eq k0 kq hk0 h

/-- 寿命读数（中文）：当 `k0 ≠ 0` 且总衰变率不为零时，寿命比
`τ0/τ(q)` 满足同一 Stern–Volmer 关系 `τ0/τ = 1 + K_SV*q`。

Lifetime reading: when `k0 ≠ 0` and the total decay rate is nonzero, the
lifetime ratio `τ0/τ(q)` satisfies the same Stern–Volmer relation
`τ0/τ = 1 + K_SV*q`. -/
theorem sternVolmer_lifetime_ratio_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q :=
  lifetimeRatio_eq_one_add k0 kq q hk0 hq

/-- 猝灭方向（中文）：若 `k0 > 0`、`kq > 0` 且 `q > 0`，则 `1 < I0/I`，
即荧光强度下降。

Quenching direction: if `k0 > 0`, `kq > 0` and `q > 0`, then `1 < I0/I`,
i.e. the fluorescence intensity decreases. -/
theorem sternVolmer_ratio_gt_one (k0 kq q : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq)
    (hq : 0 < q) :
    1 < sternVolmerRatio k0 kq q :=
  ratio_gt_one_of_pos k0 kq q hk0 hkq hq

/-- 关于浓度的单调性（中文）：若 `k0 > 0` 且 `kq > 0`，则 `I0/I` 关于
`q` 严格递增。

Monotonicity in concentration: if `k0 > 0` and `kq > 0`, then `I0/I` is
strictly increasing in `q`. -/
theorem sternVolmer_ratio_strictMono (k0 kq : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq) :
    StrictMono (fun q => sternVolmerRatio k0 kq q) :=
  ratio_strictMono_of_pos k0 kq hk0 hkq

/-! ## Concrete non-triviality witnesses

For `k0 = 2`, `kq = 3` and `q = 4` we have `K_SV = 3/2`,
`I0/I = 7`, intercept `1`, slope `3/2`, and lifetime ratio `7`.  These are
concrete rational evaluations, not definitional identities. -/

namespace Examples

/-- 示例取值（中文）：`k0 = 2`、`kq = 3`、`q = 4` 时
`I0/I = 7`。

Example value: for `k0 = 2`, `kq = 3`, `q = 4`, `I0/I = 7`. -/
theorem exampleRatio_four : sternVolmerRatio 2 3 4 = 7 := by
  norm_num [sternVolmerRatio, totalDecayRate]

/-- 示例常数（中文）：`K_SV = 3/2`。

Example constant: `K_SV = 3/2`. -/
theorem exampleConstant : sternVolmerConstant 2 3 = 3 / 2 := by
  norm_num [sternVolmerConstant]

/-- 示例截距（中文）：`q = 0` 处比值为 `1`。

Example intercept: the ratio at `q = 0` is `1`. -/
theorem exampleIntercept : sternVolmerRatio 2 3 0 = 1 := by
  norm_num [sternVolmerRatio, totalDecayRate]

/-- 示例斜率（中文）：由 `q = 0` 与 `q = 4` 两点算得的差商为 `3/2`，
等于 `K_SV`。

Example slope: the difference quotient from `q = 0` and `q = 4` is `3/2`,
equal to `K_SV`. -/
theorem exampleSlope :
    (sternVolmerRatio 2 3 4 - sternVolmerRatio 2 3 0) / (4 - 0) = 3 / 2 := by
  norm_num [sternVolmerRatio, totalDecayRate]

/-- 示例寿命比（中文）：`τ0/τ(4) = 7`，与强度比一致。

Example lifetime ratio: `τ0/τ(4) = 7`, matching the intensity ratio. -/
theorem exampleLifetime : lifetimeRatio 2 3 4 = 7 := by
  norm_num [lifetimeRatio, intrinsicLifetime, quenchedLifetime, totalDecayRate]

/-- 示例猝灭（中文）：`1 < I0/I = 7`。

Example quenching: `1 < I0/I = 7`. -/
theorem exampleGtOne : 1 < sternVolmerRatio 2 3 4 := by
  norm_num [sternVolmerRatio, totalDecayRate]

/-- 示例单调性（中文）：`I0/I(1) = 5/2 < 7 = I0/I(4)`。

Example monotonicity: `I0/I(1) = 5/2 < 7 = I0/I(4)`. -/
theorem exampleStrict :
    sternVolmerRatio 2 3 1 < sternVolmerRatio 2 3 4 := by
  norm_num [sternVolmerRatio, totalDecayRate]

/-- 主定理的实例（中文）：`k0 = 2 ≠ 0`，`kq = 3`，`q = 4` 时主定理
给出 `7 = 1 + (3/2)*4`，说明前提可满足且结论非空。

Instance of the primary theorem: for `k0 = 2 ≠ 0`, `kq = 3`, `q = 4`
the primary theorem gives `7 = 1 + (3/2)*4`, so the hypotheses are
satisfiable and the conclusion is non-vacuous. -/
theorem examplePrimaryInstance :
    sternVolmerRatio 2 3 4 = 1 + sternVolmerConstant 2 3 * 4 := by
  rw [sternVolmer_ratio_eq 2 3 4 (by norm_num)]

/-- 前提必要性（中文）：当 `k0 = 0` 时恒等式不成立，故主定理的
`k0 ≠ 0` 不是自动成立的。

Hypothesis necessity: at `k0 = 0` the identity fails, so the `k0 ≠ 0`
hypothesis of the primary theorem is not automatic. -/
theorem exampleK0ZeroFails :
    sternVolmerRatio 0 1 1 ≠ 1 + sternVolmerConstant 0 1 * 1 :=
  k0_zero_counterexample

end Examples

end

end SternVolmer
