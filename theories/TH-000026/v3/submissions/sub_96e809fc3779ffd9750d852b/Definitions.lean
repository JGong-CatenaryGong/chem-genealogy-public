import ChemLean.Kernel.Kinetics

/-!
# 能隙定律（经典强耦合 / Marcus 极限）：定义
# Energy Gap Law (Classical Strong-Coupling / Marcus Limit): definitions

理论卡 `TH-000026`（version 3）· kernel `kernel-1.0.0` ·
工具链 `leanprover/lean4:v4.36.0` · Mathlib `v4.36.0`

【中文】本模块只引入理论卡显式给出的数学对象：
* `EnergyGapLaw.barrier lam x = (lam - x)^2 / (4 * lam)`：卡片中的抛物线势垒
  $B(x)=(\\lambda-x)^2/(4\\lambda)$，其中 `lam` 是重组能 $\\lambda$、`x` 是能量隙；
* `EnergyGapLaw.EnergyGapInterface`：把卡片假设 $A>0$、$\\lambda>0$、$k_B>0$、$T>0$ 与前因子、
  重组能、Boltzmann 常数、温度一起打包的接口；字段都是显式数据或显式证明，没有任何隐藏模型；
* `EnergyGapLaw.EnergyGapInterface.rate`：卡片速率
  $k(x)=A\\exp\\!\\bigl(-B(x)/(k_B T)\\bigr)$；
* `EnergyGapLaw.EnergyGapInterface.logRate`：右端表达式
  $\\ln A-B(x)/(k_B T)$，用于陈述 $\\ln k(x)=\\ln A-B(x)/(k_B T)$；
* `EnergyGapLaw.EnergyGapInterface.toRateLaw`：把该速率视为 kernel 的标量速率律接口
  `ChemLean.Kernel.RateLaw`，供关系分析使用。

[English] This module introduces only the mathematical objects the theory card states explicitly:
* `EnergyGapLaw.barrier lam x = (lam - x)^2 / (4 * lam)`: the card's parabolic barrier
  $B(x)=(\\lambda-x)^2/(4\\lambda)$, where `lam` is the reorganization energy $\\lambda$ and `x` is
  the energy gap;
* `EnergyGapLaw.EnergyGapInterface`: an interface bundling the card hypotheses $A>0$,
  $\\lambda>0$, $k_B>0$, $T>0$ together with the prefactor, reorganization energy, Boltzmann
  constant and temperature; every field is explicit data or an explicit proof, with no hidden
  model component;
* `EnergyGapLaw.EnergyGapInterface.rate`: the card rate
  $k(x)=A\\exp\\!\\bigl(-B(x)/(k_B T)\\bigr)$;
* `EnergyGapLaw.EnergyGapInterface.logRate`: the right-hand side
  $\\ln A-B(x)/(k_B T)$, used to state $\\ln k(x)=\\ln A-B(x)/(k_B T)$;
* `EnergyGapLaw.EnergyGapInterface.toRateLaw`: the same rate viewed through the kernel's scalar
  rate-law interface `ChemLean.Kernel.RateLaw`, for relation analysis.
-/

namespace EnergyGapLaw

open ChemLean.Kernel

/--
【中文】抛物线活化势垒 $B(x)=(\\lambda-x)^2/(4\\lambda)$。`lam` 为重组能 $\\lambda$，`x` 为
能量隙。卡片只在 $\\lambda>0$ 下使用该式；$\\lambda=0$ 时 Lean 的实数除法给 $0$，但不在本形式化
的定理范围内。

[English] The parabolic activation barrier $B(x)=(\\lambda-x)^2/(4\\lambda)$. `lam` is the
reorganization energy $\\lambda$ and `x` the energy gap. The card uses this expression only for
$\\lambda>0$; at $\\lambda=0$ Lean's real division returns $0$, but that case is outside the
theorems formalized here.
-/
noncomputable def barrier (lam x : ℝ) : ℝ := (lam - x) ^ 2 / (4 * lam)

/--
【中文】卡片参数接口：前因子 $A>0$、重组能 $\\lambda>0$、Boltzmann 常数 $k_B>0$、温度 $T>0$，
外加一个无量纲的约定字段。所有假设都是结构字段，可由投影直接读取；`energyGapLaw_explicit`
给出只用四个正实数和四条正性假设的“解包”版本。

[English] Interface for the card parameters: prefactor $A>0$, reorganization energy
$\\lambda>0$, Boltzmann constant $k_B>0$, temperature $T>0$, plus a dimensionless convention
field. Every hypothesis is a structure field and can be read by projection; `energyGapLaw_explicit`
provides an unpacked version that takes only four real numbers and four positivity assumptions.
-/
structure EnergyGapInterface where
  A : ℝ
  A_pos : 0 < A
  lam : ℝ
  lam_pos : 0 < lam
  kB : ℝ
  kB_pos : 0 < kB
  T : ℝ
  T_pos : 0 < T
  convention : QuantityConvention := {
    symbol := "k(x)"
    unit := "rate-constant-units"
    reference := "energy-gap law k(x) = A * exp(-(λ - x)^2 / (4 λ k_B T))"
  }

/--
【中文】不带结构的速率表达式 $k(x)=A\\exp(-B(x)/(k_B T))$，用于“解包”定理与数值检查。

[English] Structure-free rate expression $k(x)=A\\exp(-B(x)/(k_B T))$, used by the unpacking
theorem and by numeric checks.
-/
noncomputable def rateOf (A lam kB T x : ℝ) : ℝ :=
  A * Real.exp (-(barrier lam x / (kB * T)))

namespace EnergyGapInterface

/--
【中文】卡片速率 $k(x)=A\\exp(-B(x)/(k_B T))$。

[English] The card rate $k(x)=A\\exp(-B(x)/(k_B T))$.
-/
noncomputable def rate (M : EnergyGapInterface) (x : ℝ) : ℝ :=
  M.A * Real.exp (-(barrier M.lam x / (M.kB * M.T)))

/--
【中文】对数速率右端 $\\ln A-B(x)/(k_B T)$；`log_rate_eq` 证明它等于 $\\ln k(x)$。

[English] The right-hand side $\\ln A-B(x)/(k_B T)$ of the logarithmic rate; `log_rate_eq`
proves that it equals $\\ln k(x)$.
-/
noncomputable def logRate (M : EnergyGapInterface) (x : ℝ) : ℝ :=
  Real.log M.A - barrier M.lam x / (M.kB * M.T)

/--
【中文】把能隙律的速率视为 kernel 的标量速率律接口 `ChemLean.Kernel.RateLaw`：`rate` 字段取
`M.rate`，约定字段原样保留。该定义只增加可被关系分析使用的接口，不改变主定理的任何假设。

[English] View the energy-gap rate through the kernel's scalar rate-law interface
`ChemLean.Kernel.RateLaw`: the `rate` field is `M.rate` and the convention is preserved. This
definition only exposes an interface for relation analysis and adds no assumption to the main
theorems.
-/
noncomputable def toRateLaw (M : EnergyGapInterface) : RateLaw where
  rate := M.rate
  convention := M.convention

/-- 【中文】`rate` 的定义展开。 [English] Definitional unfolding of `rate`. -/
theorem rate_def (M : EnergyGapInterface) (x : ℝ) :
    M.rate x = M.A * Real.exp (-(barrier M.lam x / (M.kB * M.T))) := rfl

/-- 【中文】`logRate` 的定义展开。 [English] Definitional unfolding of `logRate`. -/
theorem logRate_def (M : EnergyGapInterface) (x : ℝ) :
    M.logRate x = Real.log M.A - barrier M.lam x / (M.kB * M.T) := rfl

/-- 【中文】`toRateLaw` 的速率字段就是 `M.rate`。
[English] The `rate` field of `toRateLaw` is `M.rate`. -/
theorem toRateLaw_rate (M : EnergyGapInterface) (x : ℝ) :
    M.toRateLaw.rate x = M.rate x := rfl

/-- 【中文】$k_B T>0$，由 $k_B>0$ 与 $T>0$ 得到。
[English] $k_B T>0$, from $k_B>0$ and $T>0$. -/
theorem kB_mul_T_pos (M : EnergyGapInterface) : 0 < M.kB * M.T :=
  mul_pos M.kB_pos M.T_pos

/-- 【中文】结构速率与无结构速率一致。
[English] The structure rate agrees with the structure-free rate. -/
theorem rate_eq_rateOf (M : EnergyGapInterface) (x : ℝ) :
    M.rate x = rateOf M.A M.lam M.kB M.T x := rfl

end EnergyGapInterface

end EnergyGapLaw
