/-
  Proofs.LeftInterface — verbatim interface copy of the LEFT endpoint.

  theory_no: TH-000010   version: 3   submission_id: sub_07e79259aed16114d790d8bd
  repo_path: theories/TH-000010/v3/submissions/sub_07e79259aed16114d790d8bd
  repo_commit: 8a87771f895f4c9be13f44555a4614ed282d15cb
  source module of the accepted artifact: `Theory` (namespace `RACI`)

  【中文】本文件是左侧已接受形式化的接口副本：把该工件的全部源文件按依赖顺序原样
  拼接（去掉工件内部的 `import Definitions` / `import Proofs` 等模块内导入，保留全部
  外部导入）。所有声明名与签名保持原样，未作任何修改；原文件的模块注释一并保留。

  [English] Verbatim interface copy of the accepted LEFT formalization: all source files of
  the artifact are concatenated in dependency order (the artifact-internal module imports
  such as `import Definitions` / `import Proofs` are dropped, every external import is kept).
  All declaration names and signatures are unchanged; the original module comments are kept.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.StatMech

/-! ### verbatim copy of `Definitions.lean` (source module of the accepted artifact) -/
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

/-! ### verbatim copy of `Proofs/Derivation.lean` (source module of the accepted artifact) -/
/-!
# 证明：非辐射速率对可达势垒的单调性 / Proofs: monotonicity of the nonradiative rate in the access barrier

【中文】本模块证明卡片机制的核心解析事实：在 $A_{nr}>0$、$k_B>0$、$T>0$ 下，
$k_{nr}=A_{nr}\exp(-B/(k_BT))$ 关于可达势垒 $B$ 严格递减，并给出双向判据。

[English] This module proves the analytic core of the card's mechanism: for $A_{nr}>0$, $k_B>0$ and $T>0$,
the rate $k_{nr}=A_{nr}\exp(-B/(k_BT))$ is strictly decreasing in the access barrier $B$, together with the
bidirectional criterion.
-/

namespace RACI

/--
【中文】非辐射速率恒为正：$A_{nr}>0$ 即可（指数因子恒正）。

[English] The nonradiative rate is positive: $A_{nr}>0$ suffices (the exponential factor is always positive).
-/
theorem nonradiativeRate_pos {Anr B kB T : ℝ} (hAnr : 0 < Anr) :
    0 < nonradiativeRate Anr B kB T := by
  unfold nonradiativeRate
  exact mul_pos hAnr (Real.exp_pos _)

/--
【中文】势垒相等则速率相等（严格结论必须依赖严格势垒差）。

[English] Equal barriers give equal rates (a strict conclusion must rest on a strict barrier difference).
-/
theorem nonradiativeRate_eq_of_barrier_eq {Anr B₁ B₂ kB T : ℝ} (h : B₁ = B₂) :
    nonradiativeRate Anr B₁ kB T = nonradiativeRate Anr B₂ kB T := by
  rw [h]

/--
【中文】势垒严格增大则非辐射速率严格下降：若 $B_1<B_2$，则 $k_{nr}(B_2)<k_{nr}(B_1)$。
证明先把 $B_1<B_2$ 除以正数 $k_BT$，再取负号反转不等号，最后用 `Real.exp_lt_exp` 与正因子乘法保序。

[English] A strictly larger barrier gives a strictly smaller nonradiative rate: if $B_1<B_2$, then
$k_{nr}(B_2)<k_{nr}(B_1)$. The proof divides $B_1<B_2$ by the positive number $k_BT$, negates to reverse the
inequality, and then uses `Real.exp_lt_exp` together with multiplication by a positive factor.
-/
theorem nonradiativeRate_lt_of_barrier_lt {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : B₁ < B₂) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T := by
  unfold nonradiativeRate
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := div_lt_div_of_pos_right hB hkT
  have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := neg_lt_neg hdiv
  have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
    Real.exp_lt_exp.mpr hneg
  exact mul_lt_mul_of_pos_left hexp hAnr

/--
【中文】双向判据：在 $A_{nr}>0$、$k_B>0$、$T>0$ 下，$k_{nr}(B_2)<k_{nr}(B_1)$ 当且仅当 $B_1<B_2$。
反向方向用 `mul_lt_mul_iff_of_pos_left`、`Real.exp_lt_exp`、`neg_lt_neg_iff` 与 `div_lt_div_iff₀`。

[English] Bidirectional criterion: for $A_{nr}>0$, $k_B>0$ and $T>0$, $k_{nr}(B_2)<k_{nr}(B_1)$ if and only if
$B_1<B_2$. The converse direction uses `mul_lt_mul_iff_of_pos_left`, `Real.exp_lt_exp`,
`neg_lt_neg_iff` and `div_lt_div_iff₀`.
-/
theorem nonradiativeRate_lt_iff {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T ↔ B₁ < B₂ := by
  constructor
  · intro h
    unfold nonradiativeRate at h
    have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
      (mul_lt_mul_iff_of_pos_left hAnr).mp h
    have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := Real.exp_lt_exp.mp hexp
    have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := neg_lt_neg_iff.mp hneg
    have hkT : 0 < kB * T := mul_pos hkB hT
    rw [div_lt_div_iff₀ hkT hkT] at hdiv
    exact (mul_lt_mul_iff_of_pos_right hkT).mp hdiv
  · intro hB
    exact nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB

/--
【中文】指数因子的两种写法相同：$-B/(k_BT)=-\bigl((1/(k_BT))\cdot B\bigr)$，用于与 kernel 的
Boltzmann 权重 $\exp(-\beta E)$ 对齐。

[English] The two writings of the exponent agree: $-B/(k_BT)=-\bigl((1/(k_BT))\cdot B\bigr)$, which is used to
align the factor with the kernel Boltzmann weight $\exp(-\beta E)$.
-/
theorem exponent_eq_neg_beta_mul (B kB T : ℝ) :
    -(B / (kB * T)) = -((1 / (kB * T)) * B) := by
  rw [one_div_mul_eq_div]

end RACI

/-! ### verbatim copy of `Proofs/Properties.lean` (source module of the accepted artifact) -/
/-!
# 证明：量子产额的性质 / Proofs: properties of the quantum yield

【中文】本模块证明卡片量子产额 $\Phi=k_r/(k_r+k_{nr})$ 的基本性质：正性、上界 $1$、关于 $k_{nr}$ 的
严格递减性及其双向判据，以及双通道分解恒等式 $\Phi+k_{nr}/(k_r+k_{nr})=1$。

[English] This module proves the basic properties of the card's quantum yield
$\Phi=k_r/(k_r+k_{nr})$: positivity, the upper bound $1$, strict decrease in $k_{nr}$ with its
bidirectional criterion, and the two-channel decomposition identity
$\Phi+k_{nr}/(k_r+k_{nr})=1$.
-/

namespace RACI

/--
【中文】量子产额为正：$k_r>0$、$k_{nr}>0$ 时 $\Phi>0$（分母 $k_r+k_{nr}>0$）。

[English] The quantum yield is positive: $\Phi>0$ when $k_r>0$ and $k_{nr}>0$ (the denominator
$k_r+k_{nr}$ is positive).
-/
theorem quantumYield_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    0 < quantumYield kr knr := by
  unfold quantumYield
  exact div_pos hkr (add_pos hkr hknr)

/--
【中文】量子产额严格小于 1：$k_r>0$、$k_{nr}>0$ 时 $\Phi<1$（由 `div_lt_one₀` 与 $k_r<k_r+k_{nr}$）。

[English] The quantum yield is strictly below 1: $\Phi<1$ when $k_r>0$ and $k_{nr}>0$ (by `div_lt_one₀`
and $k_r<k_r+k_{nr}$).
-/
theorem quantumYield_lt_one {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    quantumYield kr knr < 1 := by
  unfold quantumYield
  have hden : 0 < kr + knr := add_pos hkr hknr
  rw [div_lt_one₀ hden]
  linarith

/--
【中文】非辐射速率越大量子产额越小：若 $k_{nr,1}<k_{nr,2}$，则 $\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$。
证明用 `div_lt_div_iff₀` 把分式不等式化为 $k_r(k_r+k_{nr,1})<k_r(k_r+k_{nr,2})$，再消去正因子 $k_r$。

[English] A larger nonradiative rate gives a smaller quantum yield: if $k_{nr,1}<k_{nr,2}$, then
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$. The proof uses `div_lt_div_iff₀` to turn the quotient inequality
into $k_r(k_r+k_{nr,1})<k_r(k_r+k_{nr,2})$ and then cancels the positive factor $k_r$.
-/
theorem quantumYield_lt_of_knr_lt {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (h : knr₁ < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ := by
  unfold quantumYield
  have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
  have hd₂ : 0 < kr + knr₂ := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  exact mul_lt_mul_of_pos_left (by linarith) hkr

/--
【中文】双向判据：在 $k_r>0$、$k_{nr,1}>0$、$k_{nr,2}>0$ 下，
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$ 当且仅当 $k_{nr,1}<k_{nr,2}$。

[English] Bidirectional criterion: for $k_r>0$, $k_{nr,1}>0$ and $k_{nr,2}>0$,
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$ if and only if $k_{nr,1}<k_{nr,2}$.
-/
theorem quantumYield_lt_iff {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (hknr₂ : 0 < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ ↔ knr₁ < knr₂ := by
  constructor
  · intro h
    unfold quantumYield at h
    have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
    have hd₂ : 0 < kr + knr₂ := add_pos hkr hknr₂
    rw [div_lt_div_iff₀ hd₂ hd₁] at h
    have h' : kr + knr₁ < kr + knr₂ := (mul_lt_mul_iff_of_pos_left hkr).mp h
    linarith
  · intro h
    exact quantumYield_lt_of_knr_lt hkr hknr₁ h

/--
【中文】非辐射速率相等则量子产额相等。

[English] Equal nonradiative rates give equal quantum yields.
-/
theorem quantumYield_eq_of_knr_eq {kr knr₁ knr₂ : ℝ} (h : knr₁ = knr₂) :
    quantumYield kr knr₁ = quantumYield kr knr₂ := by
  rw [h]

/--
【中文】双通道分解恒等式：$\Phi+k_{nr}/(k_r+k_{nr})=1$（辐射与非辐射两条衰减通道穷尽激发态布居）。
该式是卡片 $\Phi=k_r/(k_r+k_{nr})$ 的代数后果，不是卡片之外的新断言。

[English] Two-channel decomposition identity: $\Phi+k_{nr}/(k_r+k_{nr})=1$ (the radiative and nonradiative
decay channels exhaust the excited-state population). It is an algebraic consequence of the card's
$\Phi=k_r/(k_r+k_{nr})$ and not a new assertion beyond the card.
-/
theorem quantumYield_add_nonradiativeFraction {kr knr : ℝ} (hne : kr + knr ≠ 0) :
    quantumYield kr knr + knr / (kr + knr) = 1 := by
  unfold quantumYield
  have h : kr / (kr + knr) + knr / (kr + knr) = (kr + knr) / (kr + knr) := by
    rw [← add_div]
  rw [h, div_self hne]

end RACI

/-! ### verbatim copy of `Proofs/Checks.lean` (source module of the accepted artifact) -/
/-!
# 非平凡性与假设必要性检查 / Non-triviality and hypothesis-necessity checks

【中文】本模块给出：(1) 单位归一化的 kernel `PhysicalConstants` 实例（仅用于证明假设类非空，不是物理数值
断言）；(2) 主结论在具体数值上的严格不等式（非定义展开）；(3) 三条正性假设的必要性反例检查。

[English] This module provides: (1) a unit-normalized kernel `PhysicalConstants` instance (used only to show
that the hypothesis class is nonempty; it is not a claim about physical values); (2) the strict inequalities of
the main conclusion at concrete values (not definitional unfoldings); (3) necessity checks for the three
positivity hypotheses.
-/

namespace RACI

open ChemLean.Kernel

/--
【中文】单位归一化的 kernel 常数实例（$R=F=k_B=N_A=e=h=c=1$）。它只用于构造非空见证与具体检查，
不声称任何物理常数的数值。

[English] A unit-normalized kernel constants instance ($R=F=k_B=N_A=e=h=c=1$). It is used only to build
non-vacuity witnesses and concrete checks, and claims no numerical value for any physical constant.
-/
def unitConstants : PhysicalConstants := {
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num
}

/--
【中文】具体检查：$A_{nr}=k_B=T=1$ 时，势垒从 $B=0$ 升到 $B=1$ 使 $k_{nr}$ 严格下降
（$\exp(-1)<\exp(0)$）。这是主结论在具体点上的取值，不是定义恒等式。

[English] Concrete check: for $A_{nr}=k_B=T=1$, raising the barrier from $B=0$ to $B=1$ strictly lowers
$k_{nr}$ ($\exp(-1)<\exp(0)$). This is the main conclusion evaluated at concrete points, not a definitional
identity.
-/
theorem check_rate_strict_unit :
    nonradiativeRate 1 1 1 1 < nonradiativeRate 1 0 1 1 :=
  nonradiativeRate_lt_of_barrier_lt one_pos one_pos one_pos zero_lt_one

/--
【中文】具体检查：同一具体模型上量子产额严格上升。

[English] Concrete check: on the same concrete model the quantum yield strictly increases.
-/
theorem check_yield_strict_unit :
    quantumYield 1 (nonradiativeRate 1 0 1 1) < quantumYield 1 (nonradiativeRate 1 1 1 1) :=
  quantumYield_lt_of_knr_lt one_pos (nonradiativeRate_pos one_pos) check_rate_strict_unit

/--
【中文】具体检查：聚集相（$B=1$）的量子产额落在 $(0,1)$ 内。

[English] Concrete check: the quantum yield of the aggregate state ($B=1$) lies in $(0,1)$.
-/
theorem check_yield_bounds_unit :
    0 < quantumYield 1 (nonradiativeRate 1 1 1 1) ∧
    quantumYield 1 (nonradiativeRate 1 1 1 1) < 1 :=
  ⟨quantumYield_pos one_pos (nonradiativeRate_pos one_pos),
   quantumYield_lt_one one_pos (nonradiativeRate_pos one_pos)⟩

/--
【中文】假设必要性：若去掉 $A_{nr}>0$（取 $A_{nr}=0$），则两个势垒给出相同的 $k_{nr}=0$ 与相同的 $\Phi$，
主结论的严格性失效。因此 $A_{nr}>0$ 作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: without $A_{nr}>0$ (take $A_{nr}=0$) both barriers give the same $k_{nr}=0$ and
the same $\Phi$, so the strictness of the main conclusion fails. Hence $A_{nr}>0$ is kept as an explicit
hypothesis and recorded in `report.json.premise_gaps`.
-/
theorem hypothesis_Anr_pos_essential (kr B₁ B₂ kB T : ℝ) :
    nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T ∧
    quantumYield kr (nonradiativeRate 0 B₁ kB T) = quantumYield kr (nonradiativeRate 0 B₂ kB T) := by
  have h : nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T := by
    unfold nonradiativeRate
    simp
  exact ⟨h, by rw [h]⟩

/--
【中文】假设必要性：若去掉 $k_r>0$（取 $k_r=0$），则 $\Phi=0$ 与 $k_{nr}$ 无关，严格上升失效。

[English] Hypothesis necessity: without $k_r>0$ (take $k_r=0$) one has $\Phi=0$ independently of $k_{nr}$, so
the strict increase fails.
-/
theorem hypothesis_kr_pos_essential (knr₁ knr₂ : ℝ) :
    quantumYield 0 knr₁ = quantumYield 0 knr₂ := by
  unfold quantumYield
  simp

/--
【中文】假设必要性：若温度为负（取 $k_B=1$、$T=-1$），则 $k_{nr}=\exp(B)$ 随势垒上升，主结论方向反转。
因此 $T>0$（绝对温标）作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: for a negative temperature (take $k_B=1$, $T=-1$) one gets
$k_{nr}=\exp(B)$, which increases with the barrier, so the direction of the main conclusion is reversed.
Hence $T>0$ (absolute temperature) is kept as an explicit hypothesis and recorded in
`report.json.premise_gaps`.
-/
theorem hypothesis_T_pos_essential :
    nonradiativeRate 1 0 1 (-1) < nonradiativeRate 1 1 1 (-1) := by
  unfold nonradiativeRate
  have h₁ : (0 : ℝ) / (1 * (-1)) = 0 := by norm_num
  have h₂ : (1 : ℝ) / (1 * (-1)) = -1 := by norm_num
  rw [h₁, h₂, neg_zero, neg_neg]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr zero_lt_one) one_pos

end RACI

/-! ### verbatim copy of `Statements.lean` (source module of the accepted artifact) -/
/-!
# 陈述层：卡片陈述的 Lean 定理 / Statement layer: the card statements as Lean theorems

【中文】本模块给出面向关系分析的公开接口。`raci_mechanism` 是主定理，逐字对应卡片陈述：溶液相与聚集相
共享正的辐射速率 $k_r$、非辐射前因子 $A_{nr}$、温度 $T$ 与 Boltzmann 常数 $k_B$；若聚集相的可达势垒严格更大
（$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），则其 $k_{nr}$ 严格更小、$\Phi$ 严格更大。同一模块还给出：

1. `yield_gt_iff_barrier_gt`：量子产额比较与势垒比较的双向判据；
2. `raci_mechanism_of_constants`：把 $k_B$ 取为 kernel `ChemLean.Kernel.PhysicalConstants` 的字段；
3. `raci_mechanism_of_shared` / `raci_mechanism_ofRaw`：在共享参数组 `RACI.SharedParams` 上的实例化
   （结构字段由 `SharedParams.ofRaw_fields` 解包，不隐藏前提）；
4. `raci_mechanism_unit_witness`：具体见证（假设类非空）；
5. `nonradiativeRate_eq_prefactor_mul_boltzmannWeight`：与 kernel `DiscreteEnsemble.boltzmannWeight`
   的数学恒等式（不引入物理桥前提）。

[English] This module is the public interface for relation analysis. `raci_mechanism` is the primary theorem
and mirrors the card statement verbatim: the solution state and the aggregate state share the positive radiative
rate $k_r$, the nonradiative prefactor $A_{nr}$, the temperature $T$ and the Boltzmann constant $k_B$; if the
aggregate has a strictly larger access barrier ($B_{\mathrm{sol}}<B_{\mathrm{agg}}$), then its $k_{nr}$ is
strictly smaller and its $\Phi$ strictly larger. The module also provides:

1. `yield_gt_iff_barrier_gt`: the bidirectional criterion between the yield comparison and the barrier
   comparison;
2. `raci_mechanism_of_constants`: $k_B$ taken from the kernel `ChemLean.Kernel.PhysicalConstants`;
3. `raci_mechanism_of_shared` / `raci_mechanism_ofRaw`: instantiation on the shared parameter group
   `RACI.SharedParams` (its fields are unpacked by `SharedParams.ofRaw_fields`, so no premise is hidden);
4. `raci_mechanism_unit_witness`: a concrete witness (the hypothesis class is nonempty);
5. `nonradiativeRate_eq_prefactor_mul_boltzmannWeight`: a mathematical identity with the kernel
   `DiscreteEnsemble.boltzmannWeight` (no physical bridge premise is introduced).
-/

namespace RACI

open ChemLean.Kernel

/--
【中文】**主定理（锥形交叉受限可达机制）。** 设溶液相与聚集相共享正辐射速率 $k_r$、非辐射前因子
$A_{nr}$、温度 $T$ 与 Boltzmann 常数 $k_B$，非辐射速率 $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$，
量子产额 $\Phi=k_r/(k_r+k_{nr})$。若聚集相的可达势垒严格更大（$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），
则聚集相的 $k_{nr}$ 严格更小、$\Phi$ 严格更大。结论以受限可达机制与所列参数固定为前提；势垒升高本身是
输入假设，本工件不声称聚集必然提高势垒。

[English] **Primary theorem (restricted access to conical intersection mechanism).** Let the solution state and
the aggregate state share the positive radiative rate $k_r$, the nonradiative prefactor $A_{nr}$, the
temperature $T$ and the Boltzmann constant $k_B$, with nonradiative rate
$k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$ and quantum yield $\Phi=k_r/(k_r+k_{nr})$. If the aggregate
has a strictly larger access barrier ($B_{\mathrm{sol}}<B_{\mathrm{agg}}$), then its $k_{nr}$ is strictly
smaller and its $\Phi$ strictly larger. The conclusion is conditional on the restricted-access mechanism and on
holding the listed parameters fixed; the barrier increase itself is an input hypothesis, and this artifact does
not claim that aggregation necessarily raises the barrier.
-/
theorem raci_mechanism (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg kB T < nonradiativeRate Anr Bsol kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) :=
  ⟨nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB,
   quantumYield_lt_of_knr_lt hkr (nonradiativeRate_pos hAnr)
     (nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB)⟩

/--
【中文】双向判据：在共享参数固定且 $k_r>0$、$A_{nr}>0$、$k_B>0$、$T>0$ 下，
$\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ 当且仅当 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$。因此“聚集相量子产额
更高”与“聚集相可达势垒更高”在该模型内是同一件事，不存在额外的隐藏前提。

[English] Bidirectional criterion: with the shared parameters fixed and $k_r>0$, $A_{nr}>0$, $k_B>0$, $T>0$,
one has $\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ if and only if
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$. Hence "the aggregate has the higher quantum yield" and "the aggregate has
the higher access barrier" are the same statement inside this model, with no extra hidden premise.
-/
theorem yield_gt_iff_barrier_gt (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) ↔ Bsol < Bagg := by
  rw [quantumYield_lt_iff hkr (nonradiativeRate_pos hAnr) (nonradiativeRate_pos hAnr)]
  exact nonradiativeRate_lt_iff hAnr hkB hT

/--
【中文】kernel 常数实例化：把 Boltzmann 常数取为 kernel `ChemLean.Kernel.PhysicalConstants` 的字段
`kB`（其正性由字段 `kB_pos` 给出），其余假设与主定理相同。

[English] Kernel constants instantiation: the Boltzmann constant is taken to be the field `kB` of the kernel
`ChemLean.Kernel.PhysicalConstants` (its positivity is supplied by the field `kB_pos`); all other hypotheses
are those of the primary theorem.
-/
theorem raci_mechanism_of_constants (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg C.kB T < nonradiativeRate Anr Bsol C.kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol C.kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg C.kB T) :=
  raci_mechanism kr Anr C.kB T Bsol Bagg hkr hAnr C.kB_pos hT hB

/--
【中文】共享参数组实例化：对任意 `M : RACI.SharedParams`（溶液相与聚集相共享 $k_r$、$A_{nr}$、$T$、$k_B$），
若 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$，则 `M.rate Bagg < M.rate Bsol` 且
`M.yieldAt Bsol < M.yieldAt Bagg`。

[English] Shared parameter group instantiation: for any `M : RACI.SharedParams` (the solution and aggregate
states share $k_r$, $A_{nr}$, $T$ and $k_B$), if $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ then
`M.rate Bagg < M.rate Bsol` and `M.yieldAt Bsol < M.yieldAt Bagg`.
-/
theorem raci_mechanism_of_shared (M : SharedParams) {Bsol Bagg : ℝ} (hB : Bsol < Bagg) :
    M.rate Bagg < M.rate Bsol ∧ M.yieldAt Bsol < M.yieldAt Bagg :=
  raci_mechanism M.kr M.Anr M.kB M.T Bsol Bagg M.kr_pos M.Anr_pos M.kB_pos M.T_pos hB

/--
【中文】解包形式的实例化：由显式假设 $k_r>0$、$A_{nr}>0$、$T>0$ 与 kernel 常数 `C` 构造参数组，
得到与主定理相同的两条结论。结合 `SharedParams.ofRaw_fields`，结构字段不隐藏任何前提。

[English] Unpacked instantiation: from the explicit hypotheses $k_r>0$, $A_{nr}>0$, $T>0$ and the kernel
constants `C`, build the parameter group and obtain the same two conclusions as the primary theorem. Together
with `SharedParams.ofRaw_fields`, the structure fields hide no premise.
-/
theorem raci_mechanism_ofRaw (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bagg <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bsol ∧
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bsol <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bagg :=
  raci_mechanism_of_shared (SharedParams.ofRaw C kr Anr T hkr hAnr hT) hB

/--
【中文】单位归一化的共享参数组（$k_r=A_{nr}=T=1$，$k_B$ 取自 `RACI.unitConstants`）。仅用于非空见证。

[English] A unit-normalized shared parameter group ($k_r=A_{nr}=T=1$, $k_B$ from `RACI.unitConstants`). Used
only for the non-vacuity witness.
-/
def unitShared : SharedParams := SharedParams.ofRaw unitConstants 1 1 1 one_pos one_pos one_pos

/--
【中文】非空见证：主定理在具体参数组 `RACI.unitShared` 上实例化，势垒取 $B_{\mathrm{sol}}=0$、
$B_{\mathrm{agg}}=1$。因此主定理的假设类非空，结论不是空洞真命题。

[English] Non-vacuity witness: the primary theorem instantiates on the concrete parameter group
`RACI.unitShared` with barriers $B_{\mathrm{sol}}=0$ and $B_{\mathrm{agg}}=1$. Hence the hypothesis class of
the primary theorem is nonempty and the conclusion is not vacuously true.
-/
theorem raci_mechanism_unit_witness :
    unitShared.rate 1 < unitShared.rate 0 ∧ unitShared.yieldAt 0 < unitShared.yieldAt 1 :=
  raci_mechanism_of_shared unitShared zero_lt_one

/--
【中文】与 kernel 统计力学接口的数学恒等式：卡片的非辐射速率等于前因子 $A_{nr}$ 乘以单能级 kernel 系综
`RACI.accessEnsemble`（能级 $B_{\mathrm{access}}$、简并度 1、$\beta=1/(k_BT)$）的
`DiscreteEnsemble.boltzmannWeight`。该式只说明指数因子与 kernel 的 Boltzmann 权重形式相同，
不声称可达势垒是某个正则系综的微观能级，也不引入任何物理桥前提。

[English] Mathematical identity with the kernel statistical-mechanics interface: the card's nonradiative rate
equals the prefactor $A_{nr}$ times the `DiscreteEnsemble.boltzmannWeight` of the single-level kernel ensemble
`RACI.accessEnsemble` (level $B_{\mathrm{access}}$, degeneracy 1, $\beta=1/(k_BT)$). The identity only says
that the exponential factor has the same form as the kernel Boltzmann weight; it does not claim that the access
barrier is a microstate energy of some canonical ensemble, and it introduces no physical bridge premise.
-/
theorem nonradiativeRate_eq_prefactor_mul_boltzmannWeight (Anr B : ℝ) (C : PhysicalConstants) (T : ℝ)
    (hT : 0 < T) :
    nonradiativeRate Anr B C.kB T = Anr * (accessEnsemble C T B hT).boltzmannWeight () := by
  have hbeta : (1 / (C.kB * T)) * B = B / (C.kB * T) := one_div_mul_eq_div (C.kB * T) B
  have hdeg : (accessEnsemble C T B hT).degeneracy () = 1 := rfl
  have hbet : (accessEnsemble C T B hT).beta = 1 / (C.kB * T) := rfl
  have hen : (accessEnsemble C T B hT).energy () = B := rfl
  unfold nonradiativeRate ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight
  rw [hdeg, hbet, hen, hbeta, one_mul]

end RACI
