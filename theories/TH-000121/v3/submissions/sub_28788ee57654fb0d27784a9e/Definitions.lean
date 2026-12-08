/-
  Theory TH-000121 — van der Waals Equation and Critical-Point Constants
  Definitions module.

  The card fixes the one-mole van der Waals equation
  `(p + a / V_m^2) (V_m - b) = R T` with `a > 0`, `b > 0`, and `V_m > b`,
  equivalently `p = R T / (V_m - b) - a / V_m^2`.  This file introduces the
  pressure function, its first and second derivatives, the critical-point
  predicate, the critical constants `V_c = 3 b`, `T_c = 8 a / (27 R b)`,
  `p_c = a / (27 b^2)`, and the critical compressibility factor
  `Z_c = p_c V_c / (R T_c)`.

  The gas constant is taken from the kernel's `PhysicalConstants`, so `R > 0`
  is carried by the structure rather than assumed separately.  The parameters
  `a` and `b`, and the state-domain inequalities, remain explicit hypotheses of
  the theorems.  Pressure, molar volume, temperature, and the dimensionless
  compressibility factor are tagged with the corresponding kernel dimensions.

  理论卡 TH-000121 —— van der Waals状态方程与临界点常数，定义模块。

  理论卡固定一摩尔的 van der Waals 方程
  `(p + a / V_m^2) (V_m - b) = R T`，其中 `a > 0`、`b > 0`、`V_m > b`，
  等价于 `p = R T / (V_m - b) - a / V_m^2`。本文件引入压力函数及其一阶、二阶
  导数，临界点谓词，临界常数 `V_c = 3 b`、`T_c = 8 a / (27 R b)`、
  `p_c = a / (27 b^2)`，以及临界压缩因子 `Z_c = p_c V_c / (R T_c)`。

  气体常数取自 kernel 的 `PhysicalConstants`，因此 `R > 0` 由结构携带，而不是
  另行假设。参数 `a`、`b` 以及状态域不等式仍作为定理的显式假设。压力、摩尔体积、
  温度与无量纲压缩因子分别用相应的 kernel 量纲标注。
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section

namespace VDW

open ChemLean.Kernel

/-! ## The analytic van der Waals model
    解析 van der Waals 模型 -/

/-- The molar van der Waals pressure
`p = R T / (V_m - b) - a / V_m^2`.

摩尔 van der Waals 压力 `p = R T / (V_m - b) - a / V_m^2`。 -/
def vdWPressure (C : PhysicalConstants) (a b T V : ℝ) : ℝ :=
  C.R * T / (V - b) - a / V ^ 2

/-- The van der Waals equation in the product form
`(p + a / V_m^2) (V_m - b) = R T`.

乘积形式的 van der Waals 方程 `(p + a / V_m^2) (V_m - b) = R T`。 -/
def vdWEquation (C : PhysicalConstants) (a b p T V : ℝ) : Prop :=
  (p + a / V ^ 2) * (V - b) = C.R * T

/-- First derivative of the pressure with respect to molar volume at fixed
temperature: `-(R T)/(V_m - b)^2 + 2 a / V_m^3`.

定温下压力对摩尔体积的一阶导数：`-(R T)/(V_m - b)^2 + 2 a / V_m^3`。 -/
def vdWPressureDeriv (C : PhysicalConstants) (a b T V : ℝ) : ℝ :=
  -(C.R * T / (V - b) ^ 2) + 2 * a / V ^ 3

/-- Second derivative of the pressure with respect to molar volume at fixed
temperature: `2 R T/(V_m - b)^3 - 6 a / V_m^4`.

定温下压力对摩尔体积的二阶导数：`2 R T/(V_m - b)^3 - 6 a / V_m^4`。 -/
def vdWPressureSecondDeriv (C : PhysicalConstants) (a b T V : ℝ) : ℝ :=
  2 * C.R * T / (V - b) ^ 3 - 6 * a / V ^ 4

/-- A critical point of the analytic van der Waals isotherm: positive critical
temperature, the physical domain `V_m > b`, a horizontal tangent
`(∂p/∂V_m)_T = 0`, and an inflection `(∂^2p/∂V_m^2)_T = 0`.

解析 van der Waals 等温线的临界点：正临界温度、物理域 `V_m > b`、水平切线
`(∂p/∂V_m)_T = 0` 与拐点 `(∂^2p/∂V_m^2)_T = 0`。 -/
def IsCriticalPoint (C : PhysicalConstants) (a b T V : ℝ) : Prop :=
  0 < T ∧ b < V ∧
    deriv (fun x => vdWPressure C a b T x) V = 0 ∧
    deriv (deriv (fun x => vdWPressure C a b T x)) V = 0

/-! ## Critical constants
    临界常数 -/

/-- The critical molar volume `V_c = 3 b`. 临界摩尔体积 `V_c = 3 b`。 -/
def criticalVolume (b : ℝ) : ℝ := 3 * b

/-- The critical temperature `T_c = 8 a / (27 R b)`.
临界温度 `T_c = 8 a / (27 R b)`。 -/
def criticalTemperature (C : PhysicalConstants) (a b : ℝ) : ℝ :=
  8 * a / (27 * C.R * b)

/-- The critical pressure `p_c = a / (27 b^2)`.
临界压力 `p_c = a / (27 b^2)`。 -/
def criticalPressure (a b : ℝ) : ℝ := a / (27 * b ^ 2)

/-- The critical compressibility factor `Z_c = p_c V_c / (R T_c)`.
临界压缩因子 `Z_c = p_c V_c / (R T_c)`。 -/
def criticalCompressibilityFactor (C : PhysicalConstants) (a b : ℝ) : ℝ :=
  criticalPressure a b * criticalVolume b / (C.R * criticalTemperature C a b)

/-! ## Dimension tags
    量纲标注 -/

/-- Tag a numerical pressure with `Dimension.pressure`.
把数值压力标注为 `Dimension.pressure`。 -/
def pressureQuantity (p : ℝ) : Quantity Dimension.pressure := ⟨p⟩

/-- Tag a numerical molar volume with `Dimension.molarVolume`.
把数值摩尔体积标注为 `Dimension.molarVolume`。 -/
def molarVolumeQuantity (V : ℝ) : Quantity Dimension.molarVolume := ⟨V⟩

/-- Tag a numerical temperature with `Dimension.temperature`.
把数值温度标注为 `Dimension.temperature`。 -/
def temperatureQuantity (T : ℝ) : Quantity Dimension.temperature := ⟨T⟩

/-- Tag a numerical compressibility factor with `Dimension.dimensionless`.
把数值压缩因子标注为 `Dimension.dimensionless`。 -/
def compressibilityFactorQuantity (Z : ℝ) : Quantity Dimension.dimensionless := ⟨Z⟩

end VDW
