/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — definitions / 定义模块.

  【中文】本文件给出理想水溶液中弱一元酸物种分布与缓冲容量的形式化
  定义。所有物理量都是实数值，数值以 mol/L 解释；pH 是无量纲量。
  * 标准浓度 `c° = 1 mol/L`；
  * `pH h = -log₁₀(h/c°) = -log(h/c°)/log 10`；
  * 由 pH 还原氢离子浓度 `hOfPH p = c° · 10^{-p}`；
  * 物种分布 `[A⁻] = C_a K_a/(K_a+h)`、`[HA] = C_a h/(K_a+h)`；
  * 水的自偶电离 `[OH⁻] = K_w/h`；
  * 电荷平衡的净强碱浓度
    `b(h) = [A⁻] + [OH⁻] - [H⁺]`；
  * 缓冲指数 `β = ln10 · (C_a K_a h/(K_a+h)² + h + K_w/h)`。

  这些定义只使用共享 kernel 的单位约定结构
  `ChemLean.Kernel.QuantityConvention`；数值层面的分析使用 Mathlib 的
  `Real.log`、`Real.exp`、`HasDerivAt` 与 `deriv`。没有引入活度系数、
  温度依赖或多质子酸平衡。

  【English】This file gives the formal definitions for weak monoprotic
  acid speciation and buffer capacity in an ideal aqueous solution. All
  physical quantities are real numbers whose numerical values are read in
  mol/L; pH is dimensionless.
  * standard concentration `c° = 1 mol/L`;
  * `pH h = -log₁₀(h/c°) = -log(h/c°)/log 10`;
  * the inverse coordinate `hOfPH p = c° · 10^{-p}`;
  * speciation `[A⁻] = C_a K_a/(K_a+h)` and `[HA] = C_a h/(K_a+h)`;
  * water autoionisation `[OH⁻] = K_w/h`;
  * the net strong-base concentration from charge balance,
    `b(h) = [A⁻] + [OH⁻] - [H⁺]`;
  * the buffer index
    `β = ln10 · (C_a K_a h/(K_a+h)² + h + K_w/h)`.

  These definitions use only the shared kernel unit-convention structure
  `ChemLean.Kernel.QuantityConvention`; the numerical analysis uses
  Mathlib's `Real.log`, `Real.exp`, `HasDerivAt` and `deriv`. No activity
  coefficients, temperature dependence, or polyprotic equilibria are
  introduced.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open ChemLean.Kernel

namespace BUFFER

noncomputable section

/-! ### Unit and reference-state conventions / 单位与参考态约定 -/

/-- 【中文】浓度约定：数值以 mol/L 解释，参考态为固定温度下均匀、良好
搅拌的理想水溶液；物理陈述要求相关浓度严格为正。

[English] Concentration convention: numerical values are read in mol/L,
with reference to a homogeneous, well-mixed ideal aqueous solution at
fixed temperature; the physical statements require the relevant
concentrations to be strictly positive. -/
def concentrationConvention : QuantityConvention :=
  { symbol := "c"
    unit := "mol/L"
    reference := "homogeneous ideal aqueous solution at fixed temperature" }

/-- 【中文】pH 约定：`pH = -log₁₀(h/c°)`，其中 `c° = 1 mol/L`，因此 pH
是无量纲量。

[English] pH convention: `pH = -log₁₀(h/c°)`, where `c° = 1 mol/L`;
hence pH is dimensionless. -/
def pHConvention : QuantityConvention :=
  { symbol := "pH"
    unit := "dimensionless"
    reference := "pH = -log10(h/c°), c° = 1 mol/L" }

/-- 【中文】缓冲指数约定：`β = db/dpH`，在固定分析浓度 `C_a`、酸解离
常数 `K_a` 与水的离子积 `K_w` 下取值，单位为 mol/L per pH unit。

[English] Buffer-index convention: `β = db/dpH`, evaluated at fixed
analytical concentration `C_a`, acid dissociation constant `K_a`, and
water ion product `K_w`; the unit is mol/L per pH unit. -/
def bufferIndexConvention : QuantityConvention :=
  { symbol := "β"
    unit := "mol/L per pH unit"
    reference := "β = db/dpH at fixed C_a, K_a, K_w" }

/-- 【中文】标准浓度 `c° = 1 mol/L`。数值层面取 `c° = 1`。

[English] Standard concentration `c° = 1 mol/L`. At the numerical level
we take `c° = 1`. -/
def standardConcentration : ℝ := 1

theorem standardConcentration_pos : 0 < standardConcentration := by
  unfold standardConcentration
  norm_num

theorem standardConcentration_ne_zero : standardConcentration ≠ 0 :=
  ne_of_gt standardConcentration_pos

/-- 【中文】`log 10`，即自然对数意义下的十进制底的对数。

[English] `log 10`, the natural logarithm of ten. -/
def logTen : ℝ := Real.log 10

theorem logTen_pos : 0 < logTen := by
  unfold logTen
  exact Real.log_pos (by norm_num)

theorem logTen_ne_zero : logTen ≠ 0 := ne_of_gt logTen_pos

/-- 【中文】pH 作为氢离子浓度的函数：
`pH h = -log(h/c°)/log 10`。当 `h > 0` 时这就是 `-log₁₀(h/c°)`。

[English] pH as a function of hydrogen-ion concentration:
`pH h = -log(h/c°)/log 10`. For `h > 0` this is `-log₁₀(h/c°)`. -/
noncomputable def pH (h : ℝ) : ℝ :=
  - Real.log (h / standardConcentration) / logTen

/-- 【中文】pH 坐标的逆：`hOfPH p = c° · exp(-log 10 · p) = c° · 10^{-p}`。

[English] Inverse of the pH coordinate:
`hOfPH p = c° · exp(-log 10 · p) = c° · 10^{-p}`. -/
noncomputable def hOfPH (p : ℝ) : ℝ :=
  standardConcentration * Real.exp (-logTen * p)

/-- 【中文】`pH` 的 log₁₀ 形式：`pH h = -logb 10 (h/c°)`。

[English] The log₁₀ form of `pH`: `pH h = -logb 10 (h/c°)`. -/
theorem pH_eq_neg_logb (h : ℝ) :
    pH h = - Real.logb 10 (h / standardConcentration) := by
  unfold pH logTen
  rw [neg_div, Real.log_div_log]

/-- 【中文】`pK_a = -log₁₀ K_a`。

[English] `pK_a = -log₁₀ K_a`. -/
noncomputable def pKa (Ka : ℝ) : ℝ :=
  - Real.log Ka / logTen

/-- 【中文】`pK_a` 的 log₁₀ 形式：`pKa K_a = -logb 10 K_a`。

[English] The log₁₀ form of `pK_a`: `pKa K_a = -logb 10 K_a`. -/
theorem pKa_eq_neg_logb (Ka : ℝ) :
    pKa Ka = - Real.logb 10 Ka := by
  unfold pKa logTen
  rw [neg_div, Real.log_div_log]

/-- 【中文】在 `h = K_a` 处，`pH` 等于 `pK_a`。

[English] At `h = K_a`, `pH` equals `pK_a`. -/
theorem pH_at_pKa (Ka : ℝ) : pH Ka = pKa Ka := by
  unfold pH pKa standardConcentration
  norm_num

/-- 【中文】共轭碱浓度（物种分布）：
`[A⁻] = C_a K_a/(K_a+h)`。

[English] Conjugate-base concentration (speciation):
`[A⁻] = C_a K_a/(K_a+h)`. -/
def anionConc (Ca Ka h : ℝ) : ℝ :=
  Ca * Ka / (Ka + h)

/-- 【中文】未解离酸浓度（物种分布）：
`[HA] = C_a h/(K_a+h)`。

[English] Undissociated-acid concentration (speciation):
`[HA] = C_a h/(K_a+h)`. -/
def acidConc (Ca Ka h : ℝ) : ℝ :=
  Ca * h / (Ka + h)

/-- 【中文】氢氧根浓度：`[OH⁻] = K_w/h`。

[English] Hydroxide concentration: `[OH⁻] = K_w/h`. -/
def hydroxideConc (Kw h : ℝ) : ℝ :=
  Kw / h

/-- 【中文】电荷平衡给出的净强碱浓度：
`b(h) = [A⁻] + [OH⁻] - [H⁺] = C_a K_a/(K_a+h) + K_w/h - h`。

[English] Net strong-base concentration from charge balance:
`b(h) = [A⁻] + [OH⁻] - [H⁺] = C_a K_a/(K_a+h) + K_w/h - h`. -/
def strongBaseConc (Ca Ka Kw h : ℝ) : ℝ :=
  anionConc Ca Ka h + hydroxideConc Kw h - h

/-- 【中文】缓冲容量的酸贡献项（未乘 `ln10`）：
`C_a K_a h/(K_a+h)²`。

[English] Acid contribution to buffer capacity, before multiplication by
`ln10`: `C_a K_a h/(K_a+h)²`. -/
def acidTerm (Ca Ka h : ℝ) : ℝ :=
  Ca * Ka * h / (Ka + h) ^ 2

/-- 【中文】水与强酸/强碱区域的贡献项（未乘 `ln10`）：
`h + K_w/h`。

[English] Water and strong-acid/strong-base contribution, before
multiplication by `ln10`: `h + K_w/h`. -/
def waterTerm (Kw h : ℝ) : ℝ :=
  h + Kw / h

/-- 【中文】缓冲指数：
`β = ln10 · (C_a K_a h/(K_a+h)² + h + K_w/h)`，单位 mol/L per pH unit。

[English] Buffer index:
`β = ln10 · (C_a K_a h/(K_a+h)² + h + K_w/h)`, in mol/L per pH unit. -/
def bufferIndex (Ca Ka Kw h : ℝ) : ℝ :=
  logTen * (acidTerm Ca Ka h + waterTerm Kw h)

/-- 【中文】缓冲指数的酸贡献：`ln10 · C_a K_a h/(K_a+h)²`。

[English] Acid contribution to the buffer index:
`ln10 · C_a K_a h/(K_a+h)²`. -/
def acidContribution (Ca Ka h : ℝ) : ℝ :=
  logTen * acidTerm Ca Ka h

/-- 【中文】缓冲指数的水/强酸强碱贡献：`ln10 · (h + K_w/h)`。

[English] Water and strong-acid/strong-base contribution to the buffer
index: `ln10 · (h + K_w/h)`. -/
def waterContribution (Kw h : ℝ) : ℝ :=
  logTen * waterTerm Kw h

theorem bufferIndex_eq_contributions (Ca Ka Kw h : ℝ) :
    bufferIndex Ca Ka Kw h =
      acidContribution Ca Ka h + waterContribution Kw h := by
  unfold bufferIndex acidContribution waterContribution
  ring

end

end BUFFER
