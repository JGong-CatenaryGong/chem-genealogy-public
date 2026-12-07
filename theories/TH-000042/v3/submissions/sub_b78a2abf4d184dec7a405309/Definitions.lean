/-
  Butler–Volmer 方程（TH-000042）—— 定义层

  中文：本文件把 Theory Card 中的电流密度–过电位关系形式化为显式参数函数。
  英文：This file formalizes the current-density/overpotential relation of the Theory Card
        as explicit parameter functions.

  约定 / Conventions:
  * 能量单位是相干 SI 焦耳，温度单位开尔文，过电位单位伏特；所有公式在一致性 SI 数值上求值。
    Energies in coherent SI joule, temperature in kelvin, overpotential in volt;
    formulas are evaluated on coherent SI numerical values.
  * 过电位 $\eta$ 由共享 kernel 的 `ChemLean.Kernel.OverpotentialInterface.overpotential`
    （$\eta = E - E_{\mathrm{eq}}$）给出；本地不重写该定义。
    The overpotential is the shared-kernel one, $\eta = E - E_{\mathrm{eq}}$; it is not redefined here.
  * `n`、`F`、`R`、`T` 以及 `j₀`、`α_a`、`α_c` 的正性都是显式结构字段，通过
    `ButlerVolmer.order` 的投影在定理中使用，没有隐藏进 typeclass。
    Positivity of these parameters is carried by explicit structure fields and projected
    through `ButlerVolmer.order` in the theorems; nothing is hidden in a typeclass.
-/
import ChemLean.Kernel.Electrochem
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChemLean.Theory.BV

/-- 巴特勒–沃尔默模型数据集（显式参数与正性约束）。
    Butler–Volmer model data (explicit parameters with positivity constraints).

    - `constants`：物理常数界面，提供 $R>0$、$F>0$（kernel `PhysicalConstants`）。
    - `j0`：交换电流密度 $j_0>0$（A/m²）。
    - `alphaA` / `alphaC`：阳极 / 阴极传递系数 $\alpha_a, \alpha_c>0$（量纲一）。
    - `n`：单步电子转移数 $n>0$（量纲一）。
    - `T`、`T_pos`：温度 $T>0$（K）。
    - `convention`：单位与符号约定。 -/
structure ButlerVolmer where
  /-- 物理常数界面（提供 `R` 与 `F`）。 / Physical-constants interface supplying `R` and `F`. -/
  constants : ChemLean.Kernel.PhysicalConstants
  /-- 交换电流密度。 / Exchange current density. -/
  j0 : ℝ
  j0_pos : 0 < j0
  /-- 阳极传递系数。 / Anodic transfer coefficient. -/
  alphaA : ℝ
  alphaA_pos : 0 < alphaA
  /-- 阴极传递系数。 / Cathodic transfer coefficient. -/
  alphaC : ℝ
  alphaC_pos : 0 < alphaC
  /-- 单步电子转移数。 / Number of electrons in the single-step transfer. -/
  n : ℝ
  n_pos : 0 < n
  /-- 温度（K）。 / Temperature (K). -/
  T : ℝ
  T_pos : 0 < T
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "j(η)"
    unit := "A/m^2"
    reference := "j(η) = j0 * (exp(αa n F η / (R T)) - exp(-αc n F η / (R T))), η = E - E_eq"
  }

namespace ButlerVolmer

noncomputable section

/-- 阳极指数系数 $a = \alpha_a n F/(RT)$。 / Anodic exponential coefficient $a=\alpha_a nF/(RT)$. -/
def anodicRate (M : ButlerVolmer) : ℝ :=
  M.alphaA * M.n * M.constants.F / (M.constants.R * M.T)

/-- 阴极指数系数 $c = \alpha_c n F/(RT)$。 / Cathodic exponential coefficient $c=\alpha_c nF/(RT)$. -/
def cathodicRate (M : ButlerVolmer) : ℝ :=
  M.alphaC * M.n * M.constants.F / (M.constants.R * M.T)

/-- 阳极分电流密度 $j_a(\eta)=j_0\exp(a\eta)$。 / Anodic partial current density $j_a(\eta)=j_0\exp(a\eta)$. -/
def anodicCurrent (M : ButlerVolmer) (η : ℝ) : ℝ :=
  M.j0 * Real.exp (M.anodicRate * η)

/-- 阴极分电流密度 $j_c(\eta)=j_0\exp(-c\eta)$。 / Cathodic partial current density $j_c(\eta)=j_0\exp(-c\eta)$. -/
def cathodicCurrent (M : ButlerVolmer) (η : ℝ) : ℝ :=
  M.j0 * Real.exp (-(M.cathodicRate * η))

/-- 巴特勒–沃尔默电流密度
    $j(\eta)=j_0\left[\exp\left(\frac{\alpha_a nF\eta}{RT}\right)-\exp\left(-\frac{\alpha_c nF\eta}{RT}\right)\right]$。
    Butler–Volmer current density
    $j(\eta)=j_0\left[\exp(a\eta)-\exp(-c\eta)\right]$ with $a=\alpha_a nF/(RT)$, $c=\alpha_c nF/(RT)$. -/
def current (M : ButlerVolmer) (η : ℝ) : ℝ :=
  M.anodicCurrent η - M.cathodicCurrent η

/-- 小过电位线性化电流密度 $j_{\mathrm{lin}}(\eta)=j_0\frac{(\alpha_a+\alpha_c)nF}{RT}\eta$，
    即 $j_{\mathrm{lin}}(\eta) = j_0 (a + c)\eta$。
    Small-overpotential linearized current density
    $j_{\mathrm{lin}}(\eta)=j_0\frac{(\alpha_a+\alpha_c)nF}{RT}\eta = j_0(a+c)\eta$. -/
def linearCurrent (M : ButlerVolmer) (η : ℝ) : ℝ :=
  M.j0 * (M.anodicRate + M.cathodicRate) * η

/-- 平衡条件：外电势等于平衡电势（$\eta=0$）。 / Equilibrium condition: applied potential equals the equilibrium potential. -/
def atEquilibrium (_M : ButlerVolmer) (E E_eq : ℝ) : Prop :=
  E = E_eq

/-- 过电位，复用共享 kernel 的 `OverpotentialInterface.overpotential`（$\eta = E - E_{\mathrm{eq}}$）。
    注意：kernel 结构的 `transferCoeff` 字段只是占位符（要求 $0<c<1$），与卡片的 $\alpha_a,\alpha_c$ 无关，
    因此这里用 $c = 1/2$ 的平凡实例操作数，只取 `overpotential` 投影。
    Overpotential, reusing the shared-kernel `OverpotentialInterface.overpotential` ($\eta=E-E_{\mathrm{eq}}$).
    The kernel structure's `transferCoeff` field is a placeholder unrelated to the card's
    $\alpha_a,\alpha_c$; the operand only serves to reach the `overpotential` projection. -/
def etaOf (_M : ButlerVolmer) (E E_eq : ℝ) : ℝ :=
  ChemLean.Kernel.OverpotentialInterface.overpotential
    (ChemLean.Kernel.OverpotentialInterface.mk E E_eq (1/2) (by norm_num) (by norm_num))

/-- 电流密度作为外电势的函数：$J(E) = j(\eta(E))$。 / Current density as a function of the applied potential. -/
def currentAtPotential (M : ButlerVolmer) (E E_eq : ℝ) : ℝ :=
  M.current (M.etaOf E E_eq)

end

end ButlerVolmer

end ChemLean.Theory.BV
