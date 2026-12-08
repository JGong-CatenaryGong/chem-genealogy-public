/-
  TH-000165 — Arrhenius Temperature Dependence of Rate Constants
  Definitions module.

  The theory card describes a single effective kinetic channel whose rate
  constant depends on absolute temperature through the Arrhenius law
  `k(T) = A * exp(-Ea / (R * T))`, with a positive frequency factor `A`,
  a nonnegative molar activation energy `Ea >= 0`, the gas constant `R > 0`
  and absolute temperature `T > 0`.  The kernel already provides this model as
  `ChemLean.Kernel.ArrheniusInterface` together with the rate constant
  `ArrheniusInterface.rateConstant` and its positivity
  `ArrheniusInterface.rateConstant_pos`; those kernel declarations are reused
  and are *not* redefined here.

  This module adds only the derived plot coordinates used by the card:

  * `inverseTemperature T = 1 / T` is the abscissa `1/T` of the Arrhenius plot;
  * `plotSlope M = -Ea / R` is the slope of `ln k` against `1/T`;
  * `plotIntercept M = ln A` is the intercept of that line;
  * `logRateConstant M T = ln k(T)` is the ordinate of the plot;
  * `plotLine M` packages the same line as a shared kernel `AffineResponse`
    `x ↦ slope * x + intercept`, so that the Arrhenius line can be related to
    other affine calibrations through the kernel interface;
  * `rateRatio M T₁ T₂ = k(T₂) / k(T₁)` is the two-temperature ratio whose
    logarithm the card evaluates;
  * `SameKineticChannel M₁ M₂` records the card's fitting-interval hypothesis
    that `A`, `Ea` (and `R`) are the same at both temperatures, i.e. that a
    single effective kinetic channel is being followed.

  Units convention.  The kernel interface stores `k`, `A`, `Ea`, `R` and `T` as
  real numbers in coherent SI conventions: `T` in kelvin, `Ea` in joule per
  mole, `R` in joule per mole per kelvin, and `k`, `A` in the same rate-constant
  unit.  Logarithms are taken of the dimensionless numerical values in that
  declared unit, so `ln k` and `ln A` are real numbers; see `report.json` for
  the corresponding convention gap.

  理论卡 TH-000165 —— 速率常数的 Arrhenius 温度依赖，定义模块。

  理论卡描述单一有效动力学通道，其速率常数通过 Arrhenius 定律
  `k(T) = A * exp(-Ea / (R * T))` 依赖绝对温度，其中频率因子 `A > 0`、
  摩尔活化能 `Ea >= 0`、气体常数 `R > 0`、绝对温度 `T > 0`。kernel 已将该模型
  提供为 `ChemLean.Kernel.ArrheniusInterface`，并给出速率常数
  `ArrheniusInterface.rateConstant` 及其正性
  `ArrheniusInterface.rateConstant_pos`；本模块直接复用这些 kernel 声明，
  不重新定义。

  本模块只加入理论卡所需的派生绘图坐标：

  * `inverseTemperature T = 1 / T` 是 Arrhenius 图的横坐标 `1/T`；
  * `plotSlope M = -Ea / R` 是 `ln k` 对 `1/T` 的斜率；
  * `plotIntercept M = ln A` 是该直线的截距；
  * `logRateConstant M T = ln k(T)` 是图的纵坐标；
  * `plotLine M` 把同一条直线包装为共享 kernel 的 `AffineResponse`
    `x ↦ slope * x + intercept`，使 Arrhenius 直线可以通过 kernel 接口与其他
    仿射标定建立关系；
  * `rateRatio M T₁ T₂ = k(T₂) / k(T₁)` 是理论卡取对数的两温度比值；
  * `SameKineticChannel M₁ M₂` 记录理论卡的拟合区间假设：两个温度下 `A`、`Ea`
    （以及 `R`）相同，即跟踪的是单一有效动力学通道。

  单位约定：kernel 接口把 `k`、`A`、`Ea`、`R`、`T` 存为相干 SI 约定下的实数：
  `T` 以开尔文、`Ea` 以焦耳每摩尔、`R` 以焦耳每摩尔每开尔文、`k` 与 `A` 取相同
  的速率常数单位。对数作用于该声明单位下的无量纲数值，因此 `ln k`、`ln A`
  是实数；相应的约定缺口见 `report.json`。
-/
import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arrhenius

open ChemLean.Kernel

/-- Abscissa of the Arrhenius plot: the inverse absolute temperature `1 / T`. -/
noncomputable def inverseTemperature (T : ℝ) : ℝ := 1 / T

/-- Slope `-Ea / R` of the Arrhenius plot of `ln k` against `1 / T`. -/
noncomputable def plotSlope (M : ArrheniusInterface) : ℝ :=
  -(M.Ea / M.constants.R)

/-- Intercept `ln A` of the Arrhenius plot. -/
noncomputable def plotIntercept (M : ArrheniusInterface) : ℝ :=
  Real.log M.A

/-- Ordinate `ln k(T)` of the Arrhenius plot. -/
noncomputable def logRateConstant (M : ArrheniusInterface) (T : ℝ) : ℝ :=
  Real.log (M.rateConstant T)

/-- The Arrhenius plot as a shared-kernel affine response
    `x ↦ slope * x + intercept` with `x = 1 / T`. -/
noncomputable def plotLine (M : ArrheniusInterface) : AffineResponse :=
  { slope := plotSlope M, intercept := plotIntercept M }

/-- Two-temperature rate-constant ratio `k(T₂) / k(T₁)`. -/
noncomputable def rateRatio (M : ArrheniusInterface) (T₁ T₂ : ℝ) : ℝ :=
  M.rateConstant T₂ / M.rateConstant T₁

/-- Two Arrhenius parameter sets describe the same effective kinetic channel:
    the frequency factor `A`, the molar activation energy `Ea`, and the gas
    constant `R` agree.  This is the formal reading of the card's hypothesis
    that `A` and `Ea` are constant over the fitting interval and that one
    effective kinetic channel obeys the model. -/
def SameKineticChannel (M₁ M₂ : ArrheniusInterface) : Prop :=
  M₁.A = M₂.A ∧ M₁.Ea = M₂.Ea ∧ M₁.constants.R = M₂.constants.R

/-- Definitional unfolding of the kernel rate constant: `k(T) = A e^{-Ea/(RT)}`.
    This is the card's defining equation, exported as a rewrite rule. -/
theorem rateConstant_eq (M : ArrheniusInterface) (T : ℝ) :
    M.rateConstant T = M.A * Real.exp (-(M.Ea / (M.constants.R * T))) := rfl

/-- The two-temperature rate-constant ratio is positive. -/
theorem rateRatio_pos (M : ArrheniusInterface) (T₁ T₂ : ℝ) :
    0 < rateRatio M T₁ T₂ :=
  div_pos (M.rateConstant_pos T₂) (M.rateConstant_pos T₁)

/-- Definitional unfolding of the two-temperature ratio. -/
theorem rateRatio_eq (M : ArrheniusInterface) (T₁ T₂ : ℝ) :
    rateRatio M T₁ T₂ = M.rateConstant T₂ / M.rateConstant T₁ := rfl

/-- The slope of the shared-kernel affine plot line is `-Ea / R`. -/
theorem plotLine_slope (M : ArrheniusInterface) :
    (plotLine M).slope = plotSlope M := rfl

/-- The intercept of the shared-kernel affine plot line is `ln A`. -/
theorem plotLine_intercept (M : ArrheniusInterface) :
    (plotLine M).intercept = plotIntercept M := rfl

end Arrhenius
