/-
  Sabatier 原理（TH-000037）—— 定义层

  中文：本文件把 Theory Card 中的双分支火山模型形式化为显式参数结构：
        上升分支 $\alpha_A\,\Delta E+\beta_A$、下降分支 $\beta_B-\alpha_B\,\Delta E$，
        以及有效势垒（两分支的较大者）。
  英文：This file formalizes the two-branch volcano model of the Theory Card as an explicit
        parameter structure: the rising branch $\alpha_A\,\Delta E+\beta_A$, the falling branch
        $\beta_B-\alpha_B\,\Delta E$, and the effective barrier (their pointwise maximum).

  约定 / Conventions:
  * 变量 $x$ 记 $\Delta E$，即吸附结合能（绝热解吸能），以相干 SI 能量单位（焦耳）的数值表示；
    分支系数 $\alpha_A,\alpha_B$ 与 $x$ 相乘后亦为同一能量单位的数值。
    The variable `x` denotes $\Delta E$, the adsorption binding energy in coherent SI energy
    (joule) numerical values; the coefficients multiply `x` into the same energy unit.
  * Theory Card 并未要求 $\beta_A,\beta_B$ 的符号，故它们是不受约束的实数（可正可负）。
    The card imposes no sign condition on $\beta_A,\beta_B$, so they are unrestricted reals.
  * 正性约束 $\alpha_A>0$、$\alpha_B>0$ 是显式结构字段，经 `SabatierModel.alphaA_pos`、
    `SabatierModel.alphaB_pos` 投影使用，没有隐藏进 typeclass。
    The positivity constraints $\alpha_A>0$, $\alpha_B>0$ are explicit structure fields projected
    by `SabatierModel.alphaA_pos` / `SabatierModel.alphaB_pos`; nothing is hidden in a typeclass.
-/
import ChemLean.Kernel.Units

namespace ChemLean.Theory.Sabatier

noncomputable section

/-- 双分支火山模型的数据（显式参数与正性约束）。
    Two-branch volcano-model data (explicit parameters with positivity constraints).

    - `alphaA`：上升分支斜率 $\alpha_A>0$。
    - `betaA`：上升分支截距 $\beta_A$（无符号约束）。
    - `alphaB`：下降分支斜率大小 $\alpha_B>0$。
    - `betaB`：下降分支截距 $\beta_B$（无符号约束）。
    - `convention`：单位与参考态约定（能量为相干 SI 焦耳）。 -/
structure SabatierModel where
  /-- 上升分支斜率。 / Rising-branch slope. -/
  alphaA : ℝ
  alphaA_pos : 0 < alphaA
  /-- 上升分支截距。 / Rising-branch intercept. -/
  betaA : ℝ
  /-- 下降分支斜率大小（下降分支为 $\beta_B-\alpha_B x$）。 / Magnitude of the falling slope. -/
  alphaB : ℝ
  alphaB_pos : 0 < alphaB
  /-- 下降分支截距。 / Falling-branch intercept. -/
  betaB : ℝ
  /-- 单位与参考态约定。 / Units and reference-state convention. -/
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "E_eff(ΔE)"
    unit := "J"
    reference :=
      "E_eff(ΔE) = max(αA * ΔE + βA, βB - αB * ΔE), αA > 0, αB > 0; ΔE in coherent SI joule"
  }

namespace SabatierModel

/-- 上升分支 $R(x)=\alpha_A x+\beta_A$。 / Rising branch $R(x)=\alpha_A x+\beta_A$. -/
def risingBranch (M : SabatierModel) (x : ℝ) : ℝ :=
  M.alphaA * x + M.betaA

/-- 下降分支 $F(x)=\beta_B-\alpha_B x$。 / Falling branch $F(x)=\beta_B-\alpha_B x$. -/
def fallingBranch (M : SabatierModel) (x : ℝ) : ℝ :=
  M.betaB - M.alphaB * x

/-- 有效势垒 $E_{\mathrm{eff}}(x)=\max\{R(x),F(x)\}$。 / Effective barrier $E_{\mathrm{eff}}(x)$. -/
def effectiveBarrier (M : SabatierModel) (x : ℝ) : ℝ :=
  max (M.risingBranch x) (M.fallingBranch x)

/-- 火山描述符（两分支交点）$\Delta E^*=(\beta_B-\beta_A)/(\alpha_A+\alpha_B)$。
    Volcano descriptor (intersection of the two branches). -/
def volcanoDescriptor (M : SabatierModel) : ℝ :=
  (M.betaB - M.betaA) / (M.alphaA + M.alphaB)

end SabatierModel

end

end ChemLean.Theory.Sabatier
