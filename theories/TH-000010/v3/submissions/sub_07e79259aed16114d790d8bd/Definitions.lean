import ChemLean.Kernel.Units
import ChemLean.Kernel.StatMech

/-!
# 锥形交叉受限可达机制（RACI）：定义 / Restricted Access to Conical Intersection Mechanism (RACI): definitions

Theory card `TH-000010` (version 3) · kernel `kernel-1.0.0` · toolchain `leanprover/lean4:v4.36.0` · Mathlib `v4.36.0`

【中文】本模块只引入理论卡显式给出的数学对象，全部取实数值：
* `RACI.nonradiativeRate`：非辐射速率 $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$；
* `RACI.quantumYield`：量子产额 $\Phi=k_r/(k_r+k_{nr})$；
* `RACI.SharedParams`：溶液相与聚集相共享的参数组（辐射速率 $k_r$、非辐射前因子 $A_{nr}$、温度 $T$，
  以及 kernel 结构 `ChemLean.Kernel.PhysicalConstants` 提供的 Boltzmann 常数 $k_B$）。正性以显式字段
  承载，并由 `RACI.SharedParams.ofRaw` 与解包定理 `RACI.SharedParams.ofRaw_fields` 导出，不隐藏前提；
* `RACI.accessEnsemble`：把指数因子与 kernel 的 `ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight`
  对齐的单能级系综（仅用于数学恒等式，见 `Statements.lean` 的桥定理；不作物理断言）。

[English] This module introduces only the mathematical objects the theory card states explicitly, all as
real numbers:
* `RACI.nonradiativeRate`: the nonradiative rate $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$;
* `RACI.quantumYield`: the quantum yield $\Phi=k_r/(k_r+k_{nr})$;
* `RACI.SharedParams`: the parameter group shared by the solution state and the aggregate state (radiative
  rate $k_r$, nonradiative prefactor $A_{nr}$, temperature $T$, and the Boltzmann constant $k_B$ supplied by
  the kernel structure `ChemLean.Kernel.PhysicalConstants`). Positivity is carried by explicit fields and is
  exported through `RACI.SharedParams.ofRaw` and the unpacking theorem
  `RACI.SharedParams.ofRaw_fields`, so no premise is hidden;
* `RACI.accessEnsemble`: a single-level ensemble aligning the exponential factor with the kernel's
  `ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight` (used only for a mathematical identity, see the bridge
  theorem in `Statements.lean`; it makes no physical assertion).
-/

namespace RACI

open ChemLean.Kernel

/--
【中文】非辐射速率 $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$。`Anr` 为非辐射前因子 $A_{nr}$，
`B` 为可达势垒 $B_{\mathrm{access}}$，`kB` 为 Boltzmann 常数 $k_B$，`T` 为温度；返回值单位为 $\mathrm{s^{-1}}$。

[English] The nonradiative rate $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$, where `Anr` is the
nonradiative prefactor $A_{nr}$, `B` the access barrier $B_{\mathrm{access}}$, `kB` the Boltzmann
constant $k_B$ and `T` the temperature; the result has units $\mathrm{s^{-1}}$.
-/
noncomputable def nonradiativeRate (Anr B kB T : ℝ) : ℝ :=
  Anr * Real.exp (-(B / (kB * T)))

/--
【中文】量子产额 $\Phi=k_r/(k_r+k_{nr})$。`kr` 为辐射速率 $k_r$，`knr` 为非辐射速率 $k_{nr}$；返回值无量纲。

[English] The quantum yield $\Phi=k_r/(k_r+k_{nr})$, where `kr` is the radiative rate $k_r$ and `knr`
the nonradiative rate $k_{nr}$; the result is dimensionless.
-/
noncomputable def quantumYield (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/--
【中文】溶液相与聚集相共享的参数组：辐射速率 $k_r>0$、非辐射前因子 $A_{nr}>0$、温度 $T>0$，以及 kernel
结构 `ChemLean.Kernel.PhysicalConstants`（其字段 `kB_pos` 给出 $k_B>0$）。两个物态只允许可达势垒不同，
这正是卡片“其他列出的参数固定不变”的形式化。

[English] The parameter group shared by the solution state and the aggregate state: radiative rate
$k_r>0$, nonradiative prefactor $A_{nr}>0$, temperature $T>0$, together with the kernel structure
`ChemLean.Kernel.PhysicalConstants` (whose field `kB_pos` gives $k_B>0$). The two states may differ only
in the access barrier, which is exactly the card's "no other changed parameters".
-/
structure SharedParams where
  constants : PhysicalConstants
  kr : ℝ
  kr_pos : 0 < kr
  Anr : ℝ
  Anr_pos : 0 < Anr
  T : ℝ
  T_pos : 0 < T
  convention : QuantityConvention := {
    symbol := "k_r, A_nr, T, k_B"
    unit := "s^-1, s^-1, K, J/K"
    reference := "parameters shared by the solution and aggregate states (RACI mechanism)"
  }

namespace SharedParams

/--
【中文】参数组的 Boltzmann 常数 $k_B$，取自 kernel 的 `PhysicalConstants.kB`（单位 $\mathrm{J/K}$）。

[English] The Boltzmann constant $k_B$ of the parameter group, taken from the kernel's
`PhysicalConstants.kB` (units $\mathrm{J/K}$).
-/
def kB (M : SharedParams) : ℝ := M.constants.kB

/--
【中文】$k_B>0$，由 kernel 字段 `PhysicalConstants.kB_pos` 给出，不引入卡片之外的新前提。

[English] $k_B>0$, supplied by the kernel field `PhysicalConstants.kB_pos`; no premise beyond the card is
introduced.
-/
theorem kB_pos (M : SharedParams) : 0 < M.kB := M.constants.kB_pos

/--
【中文】参数组在可达势垒 `B` 处的非辐射速率 $k_{nr}$。

[English] The nonradiative rate $k_{nr}$ of the parameter group at access barrier `B`.
-/
noncomputable def rate (M : SharedParams) (B : ℝ) : ℝ :=
  nonradiativeRate M.Anr B M.kB M.T

/--
【中文】参数组在可达势垒 `B` 处的量子产额 $\Phi$。

[English] The quantum yield $\Phi$ of the parameter group at access barrier `B`.
-/
noncomputable def yieldAt (M : SharedParams) (B : ℝ) : ℝ :=
  quantumYield M.kr (M.rate B)

/--
【中文】实例化函数：由显式假设 $k_r>0$、$A_{nr}>0$、$T>0$ 与任意 kernel `PhysicalConstants` 构造参数组。

[English] Instantiation function: builds the parameter group from the explicit hypotheses $k_r>0$,
$A_{nr}>0$, $T>0$ and an arbitrary kernel `PhysicalConstants`.
-/
def ofRaw (C : PhysicalConstants) (kr Anr T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) :
    SharedParams :=
  { constants := C, kr := kr, kr_pos := hkr, Anr := Anr, Anr_pos := hAnr, T := T, T_pos := hT }

/--
【中文】解包定理：`ofRaw` 构造出的参数组逐字段等于输入，因此结构字段不隐藏任何前提。

[English] Unpacking theorem: the parameter group built by `ofRaw` agrees field by field with its inputs,
so the structure fields hide no premise.
-/
theorem ofRaw_fields (C : PhysicalConstants) (kr Anr T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).constants = C ∧
    (ofRaw C kr Anr T hkr hAnr hT).kr = kr ∧
    (ofRaw C kr Anr T hkr hAnr hT).Anr = Anr ∧
    (ofRaw C kr Anr T hkr hAnr hT).T = T :=
  ⟨rfl, rfl, rfl, rfl⟩

/--
【中文】`ofRaw` 构造出的参数组的速率就是卡片公式 $A_{nr}\exp(-B/(k_BT))$。

[English] The rate of a parameter group built by `ofRaw` is exactly the card formula
$A_{nr}\exp(-B/(k_BT))$.
-/
theorem rate_ofRaw (C : PhysicalConstants) (kr Anr T B : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).rate B = nonradiativeRate Anr B C.kB T := rfl

/--
【中文】`ofRaw` 构造出的参数组的量子产额就是卡片公式 $k_r/(k_r+k_{nr})$。

[English] The quantum yield of a parameter group built by `ofRaw` is exactly the card formula
$k_r/(k_r+k_{nr})$.
-/
theorem yieldAt_ofRaw (C : PhysicalConstants) (kr Anr T B : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr)
    (hT : 0 < T) :
    (ofRaw C kr Anr T hkr hAnr hT).yieldAt B =
      quantumYield kr (nonradiativeRate Anr B C.kB T) := rfl

end SharedParams

/--
【中文】单能级 kernel 系综：唯一能级取为可达势垒 $B_{\mathrm{access}}$，简并度取 1，逆温度取
$\beta=1/(k_BT)$。它只用于把卡片指数因子 $\exp(-B_{\mathrm{access}}/(k_BT))$ 与 kernel 的
`DiscreteEnsemble.boltzmannWeight` 对齐的数学恒等式；本定义不声称可达势垒是某个正则系综的微观能级。

[English] A single-level kernel ensemble: the only level is taken to be the access barrier
$B_{\mathrm{access}}$, the degeneracy is 1 and the inverse temperature is $\beta=1/(k_BT)$. It is used only
for the mathematical identity aligning the card's exponential factor
$\exp(-B_{\mathrm{access}}/(k_BT))$ with the kernel's `DiscreteEnsemble.boltzmannWeight`; this definition
does not claim that the access barrier is a microstate energy of some canonical ensemble.
-/
noncomputable def accessEnsemble (C : PhysicalConstants) (T B : ℝ) (hT : 0 < T) :
    DiscreteEnsemble Unit where
  energy := fun _ => B
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => by norm_num
  beta := 1 / (C.kB * T)
  beta_pos := div_pos one_pos (mul_pos C.kB_pos hT)
  nonempty := ⟨()⟩

end RACI
