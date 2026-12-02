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
import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
