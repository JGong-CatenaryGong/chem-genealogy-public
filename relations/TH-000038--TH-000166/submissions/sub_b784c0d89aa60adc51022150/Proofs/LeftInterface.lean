/-
  ChemRelation — interface copy of the LEFT endpoint theory.

  Source / 来源:
    theory_no      = TH-000038
    theory_version = 3
    submission_id  = sub_d2e369141c46dba5fd34e9ae
    repo_path      = theories/TH-000038/v3/submissions/sub_d2e369141c46dba5fd34e9ae
    module_root    = ChemLean.Kernel (kernel-1.0.0), toolchain leanprover/lean4:v4.36.0

  This file is a *verbatim copy* of the accepted artifact's `Definitions.lean`
  and of the algebraic lemma module `Proofs/Algebra.lean`, plus the primary
  declaration `SternVolmer.sternVolmer_ratio_eq` copied from `Statements.lean`.
  Declaration names and signatures are unchanged; only module wiring (this
  single-file layout) is new, as required by the relation-task layout
  (Proofs/LeftInterface.lean).  The Chinese/English docstrings are the
  original ones.

  本文件是已接受工件 `Definitions.lean`、`Proofs/Algebra.lean` 与
  `Statements.lean` 中主声明 `SternVolmer.sternVolmer_ratio_eq` 的逐字副本，
  仅按关系任务固定布局合并为单文件；声明名与签名未改动。
-/
import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SternVolmer

open ChemLean.Kernel


open ChemLean.Kernel

noncomputable section

/-- 总衰变率（中文）：在猝灭剂浓度 `q` 下，本征衰变率 `k0` 与双分子猝灭
贡献 `kq * q` 之和，`k(q) = k0 + kq * q`，单位 s⁻¹。

Total decay rate: at quencher concentration `q` the intrinsic decay rate
`k0` plus the bimolecular quenching contribution `kq * q`,
`k(q) = k0 + kq * q`, in s⁻¹. -/
def totalDecayRate (k0 kq q : ℝ) : ℝ :=
  k0 + kq * q

/-- Stern–Volmer 常数（中文）：`K_SV = kq / k0`，即 Stern–Volmer 图像的
斜率；当 `k0 ≠ 0` 时有意义，单位 M⁻¹。

Stern–Volmer constant: `K_SV = kq / k0`, the slope of the Stern–Volmer
plot; meaningful when `k0 ≠ 0`, with units M⁻¹. -/
def sternVolmerConstant (k0 kq : ℝ) : ℝ :=
  kq / k0

/-- Stern–Volmer 比值（中文）：卡片中的模型强度比
`I0/I = (k0 + kq * q) / k0`，即总衰变率与本征衰变率之比（无量纲）。

Stern–Volmer ratio: the card's model intensity ratio
`I0/I = (k0 + kq * q) / k0`, the total decay rate divided by the intrinsic
decay rate (dimensionless). -/
def sternVolmerRatio (k0 kq q : ℝ) : ℝ :=
  totalDecayRate k0 kq q / k0

/-- 本征寿命（中文）：未猝灭的单指数寿命 `τ0 = 1 / k0`，单位 s。

Intrinsic lifetime: the unquenched single-exponential lifetime
`τ0 = 1 / k0`, in s. -/
def intrinsicLifetime (k0 : ℝ) : ℝ :=
  1 / k0

/-- 猝灭后寿命（中文）：在猝灭剂浓度 `q` 下的单指数寿命
`τ(q) = 1 / (k0 + kq * q)`，单位 s。

Quenched lifetime: the single-exponential lifetime at quencher concentration
`q`, `τ(q) = 1 / (k0 + kq * q)`, in s. -/
def quenchedLifetime (k0 kq q : ℝ) : ℝ :=
  1 / totalDecayRate k0 kq q

/-- 寿命比（中文）：`τ0 / τ(q)`，即同一动态猝灭模型下的寿命读数。
在单指数、单一荧光团群体的纯动态猝灭中它与 `I0/I` 相同。

Lifetime ratio: `τ0 / τ(q)`, the lifetime reading of the same dynamic
quenching model. For purely dynamic quenching with a single exponential and
a single fluorophore population it coincides with `I0/I`. -/
def lifetimeRatio (k0 kq q : ℝ) : ℝ :=
  intrinsicLifetime k0 / quenchedLifetime k0 kq q

/-- Stern–Volmer 比值的量纲/参考约定（中文）：符号 `I0/I`，单位 `1`
（无量纲），参考态为零猝灭剂浓度 `q = 0`。

Quantity convention of the Stern–Volmer ratio: symbol `I0/I`, unit `1`
(dimensionless), referenced to zero quencher concentration `q = 0`. -/
def sternVolmerConvention : QuantityConvention where
  symbol := "I0/I"
  unit := "1"
  reference := "zero quencher concentration q = 0"

/-- 共享核 `AffineResponse` 的 Stern–Volmer 实例（中文）：斜率取
`K_SV = kq/k0`、截距取 1 的仿射响应。其 `response` 为
`q ↦ K_SV * q + 1`，正是卡片所说的直线。

Stern–Volmer instance of the shared kernel `AffineResponse`: the affine
response with slope `K_SV = kq/k0` and intercept 1, whose `response` is
`q ↦ K_SV * q + 1`, the straight line asserted by the card. -/
def sternVolmerResponse (k0 kq : ℝ) : AffineResponse where
  slope := sternVolmerConstant k0 kq
  intercept := 1
  convention := sternVolmerConvention

end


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


/-! ## Primary declaration copied from `Statements.lean` -/

theorem sternVolmer_ratio_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q :=
  ratio_eq_one_add k0 kq q hk0
end SternVolmer
