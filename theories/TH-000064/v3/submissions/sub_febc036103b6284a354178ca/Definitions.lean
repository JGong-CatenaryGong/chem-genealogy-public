/-
  SCF 能量的指数基组外推（TH-000064）—— 定义层

  中文：本文件把 Theory Card 的三参数指数模型形式化为显式参数结构：
        $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A\,e^{-Bn}$（$B>0$），
        并定义三点外推所需的比值 $r$、拟合指数参数 $B$ 与完全基组极限估计
        $E_{\infty} = E_{n+1} - (E_{n+1}-E_n)/(1-e^{B})$。
  英文：This file formalizes the three-parameter exponential model of the Theory Card as an explicit
        parameter structure: $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A\,e^{-Bn}$ ($B>0$),
        together with the ratio $r$ used for three-point extrapolation, the fitted exponent $B$, and the
        complete-basis-set-limit estimate $E_\infty = E_{n+1} - (E_{n+1}-E_n)/(1-e^{B})$.

  约定 / Conventions:
  * 基组能量采用一贯 SI 数值（J），并以共享 kernel 的 `ChemLean.Kernel.QuantityConvention` 记录符号/单位约定；
    卡片未固定能量单位，换算到一贯 SI 数值后模型形式不变。
    Basis-set energies use coherent-SI values (J), with the symbol/unit convention recorded through the
    shared kernel `ChemLean.Kernel.QuantityConvention`; the card fixes no unit and the model form is
    invariant under rescaling.
  * “连续三个基组能量”只涉及基数 $n-1, n, n+1$ 的相对位移，故以整数 $n\ge1$ 与连续指标 $n-1,n,n+1$
    表示，不引入计数单位。
    "Three successive basis-set energies" involves only the relative shift $n-1,n,n+1$ of the cardinal
    number, so an integer $n\ge1$ and consecutive indices are used; no counting unit is introduced.
  * $B>0$ 与 $0<r-1<1$ 是显式命题假设（分别为结构字段 `exponent_pos` 与定理前提），不藏进 typeclass。
    $B>0$ and $0<r-1<1$ are explicit proposition-level hypotheses (the structure field `exponent_pos`
    and a theorem hypothesis), not hidden in a typeclass.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemLean.Theory.SCFBasisExtrapolation

open ChemLean.Kernel

noncomputable section

/-- 单位与符号约定构造器（保持约定字段定义为编译期常量）。
    Constructor for the unit/symbol convention (keeps the convention field a compile-time constant). -/
def defConv (sym unit reference : String) : QuantityConvention :=
  @QuantityConvention.mk sym unit reference

/-- 三参数指数 SCF 基组模型的数据（显式参数，无隐藏假设）。

    - `limit`：完全基组极限 $E_{\mathrm{SCF}}(\infty)$（J）。
    - `amplitude`：前因子 $A$（J）。
    - `exponent` / `exponent_pos`：指数参数 $B>0$（量纲一，因基数 $n$ 为纯数）。

    Data of the three-parameter exponential SCF basis-set model (explicit parameters, no hidden
    assumptions).

    - `limit`: complete-basis-set limit $E_{\mathrm{SCF}}(\infty)$ (J).
    - `amplitude`: prefactor $A$ (J).
    - `exponent` / `exponent_pos`: exponential parameter $B>0$ (dimensionless, as $n$ is a pure number). -/
structure SCFExponentialModel where
  /-- 完全基组极限（J）。 / Complete-basis-set limit (J). -/
  limit : ℝ
  /-- 前因子（J）。 / Prefactor (J). -/
  amplitude : ℝ
  /-- 指数参数（量纲一）。 / Exponential parameter (dimensionless). -/
  exponent : ℝ
  exponent_pos : 0 < exponent
  convention : QuantityConvention :=
    defConv "E_SCF(n)" "coherent-SI energy"
      "E_SCF(n) = E_SCF(inf) + A exp(-B n), B > 0; three-point exponential CBS extrapolation"

namespace SCFExponentialModel

/-- 模型能量 $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A e^{-Bn}$（J）。
    Model energy $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A e^{-Bn}$ (J). -/
def energy (W : SCFExponentialModel) (n : ℕ) : ℝ :=
  W.limit + W.amplitude * Real.exp (-(W.exponent * (n : ℝ)))

/-- 第 $n$ 个基组能量作为 kernel 能量量（J）。 / Energy of the $n$-th basis set as a kernel energy quantity (J). -/
def energyQuantity (W : SCFExponentialModel) (n : ℕ) : Quantity Dimension.energy :=
  ⟨W.energy n⟩

/-- 等号级渐近极限：序列 $f$ 收敛到 $L$。 / Equality-level asymptotic limit: the sequence $f$ converges to $L$. -/
def TendsToLimit (f : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → |f m - L| < ε

end SCFExponentialModel

/-- 三点能量组：三段连续基组能量（J）及其非零分母假设（卡片“分母非零”条件）。
    Triple of energies: three successive basis-set energies (J) with the nonzero-denominator hypothesis
    (the card's "denominator nonzero" condition). -/
structure EnergyTriple where
  /-- $E_{n-1}$（J）。 / $E_{n-1}$ (J). -/
  Eprev : ℝ
  /-- $E_n$（J）。 / $E_n$ (J). -/
  En : ℝ
  /-- $E_{n+1}$（J）。 / $E_{n+1}$ (J). -/
  Enext : ℝ
  hden : En - Eprev ≠ 0
  convention : QuantityConvention :=
    defConv "E_{n-1}, E_n, E_{n+1}" "coherent-SI energy"
      "three consecutive basis-set energies of the exponential SCF fit"

/-- 三点外推比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$（卡片定义）。
    Three-point extrapolation ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ (card definition). -/
def threePointRatio (Eprev En Enext : ℝ) : ℝ :=
  (Enext - Eprev) / (En - Eprev)

/-- 由 $r$ 计算拟合指数 $B=-\ln(r-1)$（卡片定义，需要 $r-1>0$）。
    Fitted exponent $B=-\ln(r-1)$ from $r$ (card definition; needs $r-1>0$). -/
def fittedExponent (r : ℝ) : ℝ :=
  -Real.log (r - 1)

/-- 由 $B$ 计算完全基组极限估计 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$（卡片定义）。
    Complete-basis-set-limit estimate $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ from $B$
    (card definition). -/
def limitEstimate (En Enext B : ℝ) : ℝ :=
  Enext - (Enext - En) / (1 - Real.exp B)

end

end ChemLean.Theory.SCFBasisExtrapolation
