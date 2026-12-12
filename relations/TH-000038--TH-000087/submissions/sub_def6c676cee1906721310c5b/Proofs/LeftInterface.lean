import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
  Theory TH-000038 — Stern–Volmer Quenching (Stern–Volmer 猝灭理论)
  Definitions module / 定义模块.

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

  Model fixed in this module / 本模块固定的模型:
  * `totalDecayRate k0 kq q = k0 + kq * q` — the total decay rate k at
    quencher concentration q, card equation k = k₀ + k_q q;
  * `sternVolmerConstant k0 kq = kq / k0` — the Stern–Volmer constant
    K_SV = k_q/k₀, the slope of the Stern–Volmer plot;
  * `sternVolmerRatio k0 kq q = totalDecayRate k0 kq q / k0` — the model
    intensity ratio I₀/I, defined exactly as the card's decay-rate ratio
    (k₀ + k_q q)/k₀;
  * `intrinsicLifetime k0 = 1 / k0` — the unquenched lifetime τ₀ = 1/k₀;
  * `quenchedLifetime k0 kq q = 1 / totalDecayRate k0 kq q` — the quenched
    single-exponential lifetime τ(q) = 1/(k₀ + k_q q);
  * `lifetimeRatio k0 kq q = intrinsicLifetime k0 / quenchedLifetime k0 kq q`
    — the lifetime reading τ₀/τ(q) of the same Stern–Volmer ratio;
  * `sternVolmerConvention` — the unit/reference convention of the ratio:
    dimensionless, referenced to zero quencher concentration;
  * `sternVolmerResponse k0 kq` — the shared kernel interface
    `ChemLean.Kernel.AffineResponse` instantiated with slope K_SV and
    intercept 1, reusing the kernel's line/calibration algebra.

  The only explicit hypothesis used by the main identity is `k0 ≠ 0`,
  exactly as in the card. The quantity `sternVolmerRatio` is a model
  object: identifying it with a measured steady-state fluorescence
  intensity ratio is the dynamic-quenching model assumption recorded in
  `report.json.premise_gaps`; it is not silently postulated.

  Units and conventions / 单位与约定: q is a quencher concentration
  (mol·L⁻¹, M); k₀ is a first-order decay rate (s⁻¹); k_q is a bimolecular
  quenching rate constant (M⁻¹·s⁻¹); K_SV = k_q/k₀ has units M⁻¹; the
  intensity ratio I₀/I and the lifetime ratio τ₀/τ are dimensionless. All
  Lean quantities are real numbers in this coherent molar unit system; no
  unit conversion or standard-state correction is needed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The module imports only `ChemLean.Kernel.Response` (which supplies
  `AffineResponse` and `QuantityConvention`); the umbrella `Mathlib` module
  is deliberately avoided.
-/

namespace SternVolmer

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

end SternVolmer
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
/-
  Theory TH-000038 — Stern–Volmer Quenching (Stern–Volmer 猝灭理论)
  Proofs module / 证明模块.
-/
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
