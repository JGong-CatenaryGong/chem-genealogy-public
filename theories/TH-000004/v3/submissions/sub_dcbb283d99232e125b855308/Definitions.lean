/-
  涨落耗散定理（TH-000004）—— 定义层

  中文：本文件把 Theory Card 的离散平稳关联模型形式化为 `CorrelationSequence`：
        关联序列 $C(n)$、逆温度 $\beta$、响应 $-\beta(C(n+1)-C(n))$ 以及 Green–Kubo 部分和 $S_N$。
        正性假设（$\beta>0$、$C(0)>0$）作为显式结构字段保留，不使用 typeclass 隐藏。

  英文：This file formalizes the discrete stationary-correlation model of the Theory Card as
        `CorrelationSequence`: the correlation sequence $C(n)$, the inverse temperature $\beta$,
        the per-step response $-\beta(C(n+1)-C(n))$ and the Green–Kubo partial sum $S_N$.
        The positivity assumptions ($\beta>0$, $C(0)>0$) are explicit structure fields and are
        not hidden in a typeclass.

  约定 / Conventions:
  * 时间以离散步数 $n\in\mathbb{N}$ 计；关联值取实数（量纲视为“关联量的数值”，一致性单位）。
    Time is counted in discrete steps $n\in\mathbb{N}$; correlations are real numbers
    (numerical values of the correlated quantity in coherent units).
  * $\beta$ 为无量纲逆温度参数（卡片原文只要求 $\beta>0$ 的实数）。
    $\beta$ is a dimensionless inverse-temperature parameter (the card only requires a real $\beta>0$).
  * 时间序列的收敛一律按滤波收敛 `Tendsto ⋯ atTop (nhds ·)`，即自然数上的 $\varepsilon$–$N_0$ 定义。
    Convergence of sequences is always filter convergence `Tendsto ⋯ atTop (nhds ·)`,
    i.e. the $\varepsilon$–$N_0$ definition on the naturals.
-/
import ChemLean.Kernel.StatMech
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ChemLean.Theory.FDT

/-- 离散平稳关联模型（Theory Card 的显式参数）。
    Discrete stationary-correlation model (the explicit parameters of the Theory Card).

    - `C`：关联序列 $C(n)$，$n\in\mathbb{N}$。
    - `beta`：逆温度参数 $\beta>0$（结构字段 `beta_pos`）。
    - `beta_pos`：$\beta>0$ 的证明。
    - `C0_pos`：静止条件 $C(0)>0$ 的证明。
    - `convention`：符号、单位与参考态约定。
    - `ensemble` 相关：`beta` 与共享 kernel 的 `DiscreteEnsemble.beta` 具有相同的意义（$\beta>0$ 的逆温度），
      设置该字段可把模型与 kernel 正则系综中的 $\beta$ 相连（可选）。 -/
structure CorrelationSequence where
  /-- 关联序列 $C(n)$。 / The correlation sequence $C(n)$. -/
  C : ℕ → ℝ
  /-- 逆温度参数 $\beta$。 / The inverse-temperature parameter $\beta$. -/
  beta : ℝ
  /-- 正性 $\beta>0$。 / Positivity $\beta>0$. -/
  beta_pos : 0 < beta
  /-- 静止条件 $C(0)>0$。 / Stationarity condition $C(0)>0$. -/
  C0_pos : 0 < C 0
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "C(n), S_N"
    unit := "coherent units (dimensionless beta)"
    reference := "C(n) = <δA(0) δA(n)>; response_n = -β*(C(n+1) - C(n)); S_N = Σ_{n<N} response_n; plateau = β*C(0)"
  }

namespace CorrelationSequence

/-- 第 $n$ 步响应 $\chi_n = -\beta\,(C(n+1)-C(n))$。
    Per-step response $\chi_n = -\beta\,(C(n+1)-C(n))$. -/
def response (M : CorrelationSequence) (n : ℕ) : ℝ :=
  -(M.beta * (M.C (n + 1) - M.C n))

/-- Green–Kubo 部分和 $S_N = \sum_{n=0}^{N-1}\chi_n$（$N$ 项之和）。
    Green–Kubo partial sum $S_N = \sum_{n=0}^{N-1}\chi_n$ (sum of the first $N$ responses). -/
noncomputable def partialSum (M : CorrelationSequence) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, M.response n

/-- 逆温度的倒数（温度 $T = 1/\beta$ 的数值形式，$\beta>0$），供桥接使用。
    Reciprocal of the inverse temperature (numerical temperature $T = 1/\beta$, $\beta>0$),
    provided for bridging. -/
noncomputable def temperature (M : CorrelationSequence) : ℝ :=
  M.beta⁻¹

/-- 正性：$\beta>0$（投影结构字段）。 / Positivity $\beta>0$ (projected structure field). -/
theorem beta_pos_of (M : CorrelationSequence) : 0 < M.beta := M.beta_pos

/-- 正性：$C(0)>0$（投影结构字段）。 / Positivity $C(0)>0$ (projected structure field). -/
theorem C0_pos_of (M : CorrelationSequence) : 0 < M.C 0 := M.C0_pos

/-- 温度为正：$T=1/\beta>0$。 / The temperature is positive: $T=1/\beta>0$. -/
theorem temperature_pos_of (M : CorrelationSequence) : 0 < M.temperature :=
  inv_pos.mpr M.beta_pos

/-- 与 kernel 正则系综的接口：本模型的 $\beta$ 可作为 kernel `DiscreteEnsemble` 的逆温度。
    由 `DiscreteEnsemble.beta_pos`，kernel 系综同样要求 $\beta>0$，故可直接填入。
    Interface with the kernel canonical ensemble: the model's $\beta$ can serve as the kernel
    `DiscreteEnsemble` inverse temperature, which also requires $\beta>0$. -/
def toEnsemble {ι : Type*} [Fintype ι] (M : CorrelationSequence)
    (energy degeneracy : ι → ℝ) (dpos : ∀ i, 0 < degeneracy i) (ne : Nonempty ι) :
    ChemLean.Kernel.DiscreteEnsemble ι :=
  { energy := energy
    degeneracy := degeneracy
    degeneracy_pos := dpos
    beta := M.beta
    beta_pos := M.beta_pos
    nonempty := ne }

@[simp] theorem toEnsemble_beta {ι : Type*} [Fintype ι] (M : CorrelationSequence)
    (energy degeneracy : ι → ℝ) (dpos : ∀ i, 0 < degeneracy i) (ne : Nonempty ι) :
    (M.toEnsemble energy degeneracy dpos ne).beta = M.beta := rfl

/-- 平台值 $\beta\,C(0)$。 / The plateau value $\beta\,C(0)$. -/
def plateau (M : CorrelationSequence) : ℝ :=
  M.beta * M.C 0

/-- 缩放后的关联尾项 $\beta\,C(N)$。 / The scaled correlation tail $\beta\,C(N)$. -/
def scaledTail (M : CorrelationSequence) (N : ℕ) : ℝ :=
  M.beta * M.C N

/-- $S_N$ 收敛到平台值（自然数上的 $\varepsilon$–$N_0$ 意义）。
    $S_N$ converges to the plateau value (in the $\varepsilon$–$N_0$ sense on the naturals). -/
def PartSumsConverge (M : CorrelationSequence) : Prop :=
  Filter.Tendsto M.partialSum Filter.atTop (nhds M.plateau)

/-- 缩放后的关联尾项趋于零。 / The scaled correlation tail tends to zero. -/
def ScaledTailVanishes (M : CorrelationSequence) : Prop :=
  Filter.Tendsto M.scaledTail Filter.atTop (nhds 0)

end CorrelationSequence

end ChemLean.Theory.FDT
