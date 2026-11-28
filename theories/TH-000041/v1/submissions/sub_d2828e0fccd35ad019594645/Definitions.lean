/-
Rehm–Weller 方程（TH-000041）的定义层。

Theory Card 的自然语言表述是：

  对于给体–受体对，在明确的氧化还原与静电约定下，光诱导电子转移自由能
  由氧化电位、还原电位、激发能和库仑修正项共同决定，

其英文式子为

  ΔG_ET = E_ox − E_red − E_00 − e² / (4 π ε₀ ε_s a)。

本文件只把 Theory Card 中点名的物理量与这两条式子写成 Lean 定义：
`coulombWork` 是库仑功项，`deltaG` 是扣掉氧化电位、还原电位与激发能之后
的剩余量。不引入任何 Card 之外的前提，也不断言任何额外的物理结论。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RehmWeller

noncomputable section

/-- 一个给体–受体对的全部热力学量，均取实数值，并处在同一套固定单位制下。

* `Eox`   —— 给体的氧化电位；
* `Ered`  —— 受体的还原电位；
* `E00`   —— 给体的零–零（0–0）激发能；
* `e`     —— 元电荷；
* `eps0`  —— 真空介电常数 `ε₀`；
* `epsS`  —— 溶剂的相对介电常数 `ε_s`；
* `a`     —— 给体–受体间距。

Theory Card 说该式成立「在明确的氧化还原与静电约定下」，却没有把这两类
约定写出来。本形式化采取的解释是：所有分量都是同一套单位制下的实数，
因此电位与能量的数值可以直接相减（能量以 eV 计时，即通常的 1 V ↔ 1 eV
约定）。这是一个**建模选择**，记在 `manifest.json` 的
`modeling_choices` 与 `report.json` 的 `gaps` 里；它不是额外的物理假设。 -/
structure Pair where
  /-- 给体的氧化电位。 -/
  Eox : ℝ
  /-- 受体的还原电位。 -/
  Ered : ℝ
  /-- 给体的零–零激发能。 -/
  E00 : ℝ
  /-- 元电荷。 -/
  e : ℝ
  /-- 真空介电常数 `ε₀`。 -/
  eps0 : ℝ
  /-- 溶剂的相对介电常数 `ε_s`。 -/
  epsS : ℝ
  /-- 给体–受体间距。 -/
  a : ℝ

/-- 库仑功项 `e ^ 2 / (4 * π * ε₀ * ε_s * a)`，即 Card 式子中被减去的
最后一项。 -/
def coulombWork (p : Pair) : ℝ :=
  p.e ^ 2 / (4 * Real.pi * p.eps0 * p.epsS * p.a)

/-- 光诱导电子转移的吉布斯自由能 `ΔG_ET`：氧化电位减去还原电位，再减去
激发能与库仑功项。 -/
def deltaG (p : Pair) : ℝ :=
  p.Eox - p.Ered - p.E00 - coulombWork p

/-- 电子转移是否放能（exergonic）：`ΔG_ET < 0`。 -/
def Exergonic (p : Pair) : Prop :=
  deltaG p < 0

end

end RehmWeller
