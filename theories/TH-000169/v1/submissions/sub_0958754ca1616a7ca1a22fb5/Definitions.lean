/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Definitions module.

  The card states the equilibrium mean occupations of a single energy level `ε`
  in a noninteracting quantum gas coupled to a particle reservoir:
  `f_FD(ε) = 1 / (exp(β(ε-μ)) + 1)` and
  `f_BE(ε) = 1 / (exp(β(ε-μ)) - 1)`, with `β = (k_B T)^{-1}`.
  In the dilute limit the common Maxwell–Boltzmann factor is
  `exp(-β(ε-μ))`.

  We introduce the dimensionless variable `x = β(ε-μ)` and define the three
  functions first on `x` (`fdX`, `beX`, `mbX`) and then on the physical
  variables `β, ε, μ` (`fFD`, `fBE`, `fMB`).  The denominator
  `exp(β(ε-μ)) - 1` of the Bose–Einstein expression is given its own name
  `boseDenom`, because the card explicitly requires it to be positive.
  No dynamics, Hamiltonian, or many-body state space is introduced: only the
  closed-form occupation functions and the finite two-state fermionic kernel
  ensemble used for the kernel bridge.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，定义模块。

  理论卡给出非相互作用量子气体中与粒子库平衡时单个能级 `ε` 的平均占据：
  `f_FD(ε) = 1 / (exp(β(ε-μ)) + 1)` 与
  `f_BE(ε) = 1 / (exp(β(ε-μ)) - 1)`，其中 `β = (k_B T)^{-1}`。
  稀薄极限下的共同 Maxwell–Boltzmann 因子为 `exp(-β(ε-μ))`。

  这里引入无量纲变量 `x = β(ε-μ)`，先在 `x` 上定义三个函数
  （`fdX`、`beX`、`mbX`），再在物理变量 `β, ε, μ` 上定义
  （`fFD`、`fBE`、`fMB`）。Bose–Einstein 表达式的分母
  `exp(β(ε-μ)) - 1` 单独命名为 `boseDenom`，因为理论卡明确要求它为正。
  工件不引入动力学、Hamiltonian 或多体状态空间，只包含闭式占据函数以及
  用于 kernel 桥接的有限二态费米子系综。
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import ChemLean.Kernel.StatMech

namespace FDBE

/-- Dimensionless Fermi–Dirac occupation `f_FD(x) = 1 / (exp x + 1)`.

无量纲 Fermi–Dirac 占据 `f_FD(x) = 1 / (exp x + 1)`。
-/
noncomputable def fdX (x : ℝ) : ℝ := 1 / (Real.exp x + 1)

/-- Dimensionless Bose–Einstein occupation `f_BE(x) = 1 / (exp x - 1)`.

无量纲 Bose–Einstein 占据 `f_BE(x) = 1 / (exp x - 1)`。
-/
noncomputable def beX (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

/-- Dimensionless Maxwell–Boltzmann factor `f_MB(x) = exp(-x)`.

无量纲 Maxwell–Boltzmann 因子 `f_MB(x) = exp(-x)`。
-/
noncomputable def mbX (x : ℝ) : ℝ := Real.exp (-x)

/-- Fermi–Dirac mean occupation at energy `ε`, inverse temperature `β`, and
chemical potential `μ`: `f_FD(ε) = 1 / (exp(β(ε-μ)) + 1)`.

能量 `ε`、逆温度 `β`、化学势 `μ` 处的 Fermi–Dirac 平均占据：
`f_FD(ε) = 1 / (exp(β(ε-μ)) + 1)`。
-/
noncomputable def fFD (β ε μ : ℝ) : ℝ := fdX (β * (ε - μ))

/-- Bose–Einstein mean occupation at energy `ε`, inverse temperature `β`, and
chemical potential `μ`: `f_BE(ε) = 1 / (exp(β(ε-μ)) - 1)`.

能量 `ε`、逆温度 `β`、化学势 `μ` 处的 Bose–Einstein 平均占据：
`f_BE(ε) = 1 / (exp(β(ε-μ)) - 1)`。
-/
noncomputable def fBE (β ε μ : ℝ) : ℝ := beX (β * (ε - μ))

/-- Maxwell–Boltzmann factor at energy `ε`: `f_MB(ε) = exp(-β(ε-μ))`.

能量 `ε` 处的 Maxwell–Boltzmann 因子：`f_MB(ε) = exp(-β(ε-μ))`。
-/
noncomputable def fMB (β ε μ : ℝ) : ℝ := mbX (β * (ε - μ))

/-- Bose–Einstein denominator `exp(β(ε-μ)) - 1`.

The card requires this quantity to be positive for the bosonic expression to
describe a positive mean occupation.

Bose–Einstein 分母 `exp(β(ε-μ)) - 1`。

理论卡要求该量为正，玻色表达式才给出正的平均占据。
-/
noncomputable def boseDenom (β ε μ : ℝ) : ℝ := Real.exp (β * (ε - μ)) - 1

/-- The two-state fermionic kernel ensemble: microstate `0` is empty (energy
`0`) and microstate `1` is occupied (energy `ε - μ`), both with degeneracy one
and inverse temperature `β > 0`.

This is the finite canonical ensemble used only to exhibit the Fermi–Dirac
occupation as the probability of the occupied state; it is not a model of the
full many-body system.

二态费米子 kernel 系综：微观状态 `0` 为空态（能量 `0`），状态 `1` 为占据态
（能量 `ε - μ`），简并度均为 1，逆温度为 `β > 0`。

该有限正则系综仅用于把 Fermi–Dirac 占据实现为占据态的概率，并不是完整多体
体系的模型。
-/
noncomputable def fermionEnsemble (β ε μ : ℝ) (hβ : 0 < β) :
    ChemLean.Kernel.DiscreteEnsemble (Fin 2) where
  energy i := (i : ℝ) * (ε - μ)
  degeneracy _ := 1
  degeneracy_pos _ := one_pos
  beta := β
  beta_pos := hβ
  nonempty := ⟨0⟩

end FDBE
