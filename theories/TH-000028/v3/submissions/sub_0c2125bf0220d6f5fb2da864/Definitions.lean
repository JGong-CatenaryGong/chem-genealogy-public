/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Definitions module.

  The card states that, for a Förster model with positive Förster radius `R₀`,
  the energy-transfer efficiency is
  `E(R) = 1 / (1 + (R / R₀)^6)`, hence `E(R₀) = 1/2` and `R₀` is the 50 %
  transfer distance.  The card further says that weak dipole–dipole coupling,
  the spectral overlap integral, and the orientation factor are absorbed into
  `R₀`, and that coherent or multichromophore effects are excluded.

  Distances are tagged with the kernel's SI length dimension using
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.length`; efficiencies are
  dimensionless quantities.  The real-valued function `transferEfficiency`
  carries the card's formula, and the tagged wrappers only record dimensions.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），定义模块。

  理论卡声明：对具有正 Förster 半径 `R₀` 的 Förster 模型，能量转移效率为
  `E(R) = 1 / (1 + (R / R₀)^6)`，因此 `E(R₀) = 1/2`，`R₀` 就是 50% 转移距离。
  理论卡还说明弱偶极—偶极耦合、光谱重叠积分和取向因子已吸收进 `R₀`，
  且不包含相干或多发色团效应。

  距离用 kernel 的 SI 长度量纲标注，即
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.length`；效率是无量纲量。
  实值函数 `transferEfficiency` 承载理论卡公式，带量纲的包装只记录量纲。
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic

noncomputable section

namespace Forster

open ChemLean.Kernel

/-- Real-valued Förster transfer efficiency
`E(R) = 1 / (1 + (R / R₀)^6)`, exactly the card's efficiency formula.

实值 Förster 转移效率 `E(R) = 1 / (1 + (R / R₀)^6)`，与理论卡的效率公式一致。 -/
def transferEfficiency (R R0 : ℝ) : ℝ :=
  1 / (1 + (R / R0) ^ 6)

/-- Dimensionless transfer efficiency as a function of length-tagged distances.

以长度量纲标注的距离为自变量的无量纲转移效率。 -/
def efficiency (R R0 : Quantity Dimension.length) : Quantity Dimension.dimensionless :=
  ⟨transferEfficiency R.val R0.val⟩

/-- A Förster model is specified by a positive Förster radius `R₀`; the spectral
overlap integral and orientation factor are already absorbed into it, as the
card states.

Förster 模型由正的 Förster 半径 `R₀` 指定；按理论卡，光谱重叠积分和取向因子
已经吸收进 `R₀`。 -/
structure ForsterModel where
  /-- Förster radius, tagged as a length. / Förster 半径，带长度量纲。 -/
  R0 : Quantity Dimension.length
  /-- Positivity of the Förster radius. / Förster 半径的正性。 -/
  R0_pos : 0 < R0.val

/-- Efficiency of a Förster model at a length-tagged donor–acceptor distance.

Förster 模型在带长度量纲的供体—受体距离处的效率。 -/
def modelEfficiency (m : ForsterModel) (R : Quantity Dimension.length) :
    Quantity Dimension.dimensionless :=
  efficiency R m.R0

/-- Ratio form of the efficiency, with dimensionless ratio `q = R / R₀`.

效率的比值形式，其中 `q = R / R₀` 是无量纲比值。 -/
def ratioEfficiency (q : ℝ) : ℝ :=
  1 / (1 + q ^ 6)

/-- Förster transfer rate in the weak-coupling rate model:
`k_T(R) = k_D (R₀ / R)^6`, where `k_D` is the donor decay rate.

弱耦合速率模型中的 Förster 转移速率：
`k_T(R) = k_D (R₀ / R)^6`，其中 `k_D` 是供体衰变速率。 -/
def transferRate (kD R R0 : ℝ) : ℝ :=
  kD * (R0 / R) ^ 6

/-- Efficiency expressed through transfer and donor decay rates:
`E = k_T / (k_T + k_D)`.

用转移速率与供体衰变速率表示的效率：`E = k_T / (k_T + k_D)`。 -/
def rateEfficiency (kD kT : ℝ) : ℝ :=
  kT / (kT + kD)

/-- The unit Förster model with `R₀ = 1` in coherent SI length units.  It is
used only to exhibit concrete, non-vacuous evaluations of the card's formula.

单位 Förster 模型，取连贯 SI 长度单位下的 `R₀ = 1`；只用于给出理论卡公式的
具体非空数值检验。 -/
def unitModel : ForsterModel where
  R0 := ⟨1⟩
  R0_pos := by norm_num

end Forster
