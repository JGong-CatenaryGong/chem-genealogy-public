/-
  Eyring 过渡态理论（TH-000003）—— 定义层

  中文：本文件把 Theory Card 中的 Eyring 速率表达式形式化为显式参数函数：
        $k = \kappa (k_B T / h)\exp(-\Delta G^\ddagger/(k_B T))$ 与 $\kappa = 1$ 时的理想过渡态速率
        $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$。
  英文：This file formalizes the Eyring rate expression of the Theory Card as explicit parameter
        functions: $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ and the ideal transition-state
        rate $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ at $\kappa = 1$.

  约定 / Conventions:
  * 物理常数 $(k_B, h)$ 复用共享 kernel 的 `ChemLean.Kernel.PhysicalConstants`（含 $k_B>0$、$h>0$ 字段），
    不本地重写。
    The physical constants $(k_B, h)$ are the shared-kernel `ChemLean.Kernel.PhysicalConstants`
    (with $k_B>0$, $h>0$ fields); they are not redefined locally.
  * 所有公式在一贯 SI 数值上求值：$\Delta G^\ddagger$ 单位 J，$T$ 单位 K，$k$ 单位 s⁻¹（一阶）。
    All formulas are evaluated on coherent SI values: $\Delta G^\ddagger$ in J, $T$ in K, $k$ in s⁻¹
    (first order).
  * $T>0$ 与 $\kappa>0$ 是 `EyringModel` 的显式结构字段；$\Delta G^\ddagger$ 可为任意实数
    （卡片未约束其符号）。定理中通过投影使用，未隐藏进 typeclass。
    $T>0$ and $\kappa>0$ are explicit structure fields of `EyringModel`; $\Delta G^\ddagger$ is an
    arbitrary real (the card does not constrain its sign). The theorems use these through
    projections; nothing is hidden in a typeclass.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace ChemLean.Theory.Eyring

/-- Eyring 过渡态模型数据集（显式参数与正性约束）。
    Eyring transition-state model data (explicit parameters with positivity constraints).

    - `constants`：物理常数界面，提供 $k_B>0$、$h>0$（kernel `PhysicalConstants`）。
    - `T` / `T_pos`：温度 $T>0$（K）。
    - `deltaG`：活化 Gibbs 自由能 $\Delta G^\ddagger$（J，可正可负）。
    - `kappa` / `kappa_pos`：透射系数 $\kappa>0$（量纲一；吸收再穿越与隧穿修正）。
    - `convention`：单位与符号约定。 -/
structure EyringModel where
  /-- 物理常数界面（提供 $k_B$ 与 $h$）。 / Physical-constants interface supplying $k_B$ and $h$. -/
  constants : ChemLean.Kernel.PhysicalConstants
  /-- 温度（K）。 / Temperature (K). -/
  T : ℝ
  T_pos : 0 < T
  /-- 活化 Gibbs 自由能 $\Delta G^\ddagger$（J）。 / Activation Gibbs energy (J). -/
  deltaG : ℝ
  /-- 透射系数 $\kappa>0$。 / Transmission coefficient $\kappa>0$. -/
  kappa : ℝ
  kappa_pos : 0 < kappa
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "k"
    unit := "1/s"
    reference := "k = κ (kB T / h) exp(-ΔG‡ / (kB T)), first-order activated-complex model"
  }

namespace EyringModel

noncomputable section

/-- 普适频率因子 $k_B T / h$（s⁻¹）。 / Universal frequency factor $k_B T/h$ (s⁻¹). -/
def frequencyFactor (M : EyringModel) : ℝ :=
  M.constants.kB * M.T / M.constants.h

/-- 无量纲活化因子参数 $\Delta G^\ddagger/(k_B T)$。 / Dimensionless activation parameter $\Delta G^\ddagger/(k_B T)$. -/
def activationParameter (M : EyringModel) : ℝ :=
  M.deltaG / (M.constants.kB * M.T)

/-- 指数活化因子 $\exp(-\Delta G^\ddagger/(k_B T))$。 / Exponential activation factor $\exp(-\Delta G^\ddagger/(k_B T))$. -/
def exponentialFactor (M : EyringModel) : ℝ :=
  Real.exp (-(M.deltaG / (M.constants.kB * M.T)))

/-- 理想过渡态速率 $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$（s⁻¹）。
    Ideal transition-state rate $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ (s⁻¹). -/
def idealRate (M : EyringModel) : ℝ :=
  M.frequencyFactor * M.exponentialFactor

/-- Eyring 实际速率 $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T)) = \kappa\, k_{\mathrm{ideal}}$（s⁻¹）。
    Eyring actual rate $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T)) = \kappa\, k_{\mathrm{ideal}}$ (s⁻¹). -/
def rate (M : EyringModel) : ℝ :=
  M.kappa * M.frequencyFactor * M.exponentialFactor

end

end EyringModel

end ChemLean.Theory.Eyring
