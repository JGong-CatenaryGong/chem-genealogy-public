/-
  Theory TH-000016 — External Calibration (外标法)
  Definitions module.

  Theory Card (statement_zh): 设标准模型响应为 m(c+x)+b，外标模型响应为
  m_ext(c+x)+b_ext，其中 c 为未知浓度、x 为加入量、m 与 m_ext 为灵敏度、
  b 与 b_ext 为空白信号。两者对所有 x 都相等当且仅当 m=m_ext 且 b=b_ext。
  该结论是线性校准的代数可识别性陈述，以相同线性响应形式为前提，不处理
  非线性、漂移或基体效应。

  Theory Card (statement_en): Let a standard model have response m(c+x)+b and
  an external calibration model have response m_ext(c+x)+b_ext, where c is the
  unknown concentration, x is the added amount, m,m_ext are sensitivities, and
  b,b_ext are blank signals. The two responses agree for every x if and only
  if m=m_ext and b=b_ext. This is an algebraic identifiability statement for
  linear calibration; it assumes the same linear response form and does not
  account for nonlinearity, drift, or matrix effects.

  Model fixed in this module (exactly the model named by the card):
  * the shared kernel structure `ChemLean.Kernel.AffineResponse` represents a
    linear calibration model `S(t) = slope * t + intercept`; its field `slope`
    is the sensitivity m (m_ext) and its field `intercept` is the blank signal
    b (b_ext) — the card's five scalars are thus M.slope, N.slope, M.intercept,
    N.intercept and the unknown concentration c;
  * `totalConcentration c x = c + x` names the total concentration presented
    to the instrument;
  * `responseUnderAddition M c x = M.response (c + x)` names the standard
    model's response under an addition x; by the kernel definition of
    `AffineResponse.response` this is exactly `m(c+x)+b`. The external model's
    response is the same construction applied to the external model N.

  No physical bridge premise is introduced here. The kernel's affine response
  interface already carries the card's linear response form; the only local
  definitions are the two naming wrappers above (registered in
  `manifest.json.provisional_definitions`).

  Units and conventions: the card fixes no units. All quantities are modelled
  as bare real numbers: c is a concentration, x an added concentration, the
  slopes m, m_ext carry response-per-concentration and the intercepts b, b_ext
  carry the response unit. No unit conversion is performed and no positivity
  or nonnegativity is assumed; the card's statement is purely algebraic in the
  real numbers. This convention is recorded in `report.json`
  (`premise_gaps` and `units_conventions`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only the shared kernel module `ChemLean.Kernel.Response` (and its minimal
  Mathlib dependencies) is imported; the umbrella `Mathlib` module is
  deliberately avoided.
-/
import ChemLean.Kernel.Response

namespace ExternalCalibration

open ChemLean.Kernel

/-- 总浓度（中文）：未知浓度 `c` 与加入量 `x` 之和 `c + x`，即仪器响应所
对应的总分析物浓度。Lean 中以实数建模，不作非负性限制。

Total concentration: the unknown concentration `c` plus the added amount `x`,
i.e. `c + x`, the total analyte concentration seen by the instrument. It is
modelled as a real number; no nonnegativity restriction is imposed. -/
def totalConcentration (c x : ℝ) : ℝ := c + x

/-- 加入量 `x` 下的响应（中文）：把仿射校准模型 `M` 在总浓度 `c + x` 处
求值，即 `M.slope * (c + x) + M.intercept`；这里复用 kernel 的
`AffineResponse.response`，`M.slope` 即卡片中的灵敏度，`M.intercept` 即
空白信号。

Response under an addition `x`: evaluate the affine calibration model `M` at
the total concentration `c + x`, i.e. `M.slope * (c + x) + M.intercept`. This
reuses the kernel's `AffineResponse.response`; `M.slope` is the card's
sensitivity and `M.intercept` is the card's blank signal. -/
def responseUnderAddition (M : AffineResponse) (c x : ℝ) : ℝ :=
  M.response (totalConcentration c x)

end ExternalCalibration
