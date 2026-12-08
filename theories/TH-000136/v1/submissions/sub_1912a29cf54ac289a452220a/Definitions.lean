/-
  Rouse Normal Modes and Relaxation Spectrum — definitions.
  Rouse 简正模与松弛谱 — 定义文件。

  This file introduces the cosine normal modes of the free-end, free-draining
  Rouse chain, the discrete Rouse (Neumann) dynamical operator, its eigenvalue
  spectrum, the mode amplitude and relaxation-rate data, and the ensemble
  average interface used to state the mode autocorrelation law.
  本文件引入自由端、自由排水 Rouse 链的余弦简正模、离散 Rouse（Neumann）
  动力学算子及其本征值谱、模式振幅与松弛速率数据，以及用于陈述模式
  自相关律的系综平均接口。

  Conventions / 约定:
  * beads are indexed `0, …, N-1` (bead `i` is the `(i+1)`-th bead);
    the card's `cos[pπ(i-1/2)/N]` with `i = 1, …, N` becomes
    `cos[θ(j+1/2)]` with `j = 0, …, N-1` and `θ = pπ/N`;
  * positions are treated one Cartesian component at a time; the three
    components are statistically identical and independent, so the
    three-dimensional mean-square mode amplitude is three times the scalar
    one.  The card's formulas are for the full vector; the factor is
    recorded in `report.json`.
    位置按笛卡尔分量逐一处理；三个分量统计独立且同分布，故三维均方
    模式振幅为标量值的三倍。卡片公式针对完整矢量；该因子记录在
    `report.json` 中。
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

/-! ### Cosine normal modes / 余弦简正模 -/

/-- Rouse cosine kernel `c_p(j) = cos(p π (j + 1/2) / N)`.

Rouse 余弦核 `c_p(j) = cos(p π (j + 1/2) / N)`。 -/
def cosKernel (N p : ℕ) (j : ℕ) : ℝ :=
  Real.cos ((p : ℝ) * Real.pi * ((j : ℝ) + 1 / 2) / (N : ℝ))

/-- Rouse mode `X_p` of a scalar bead trajectory `R`:
`X_p = sqrt(2/N) * Σ_j R_j c_p(j)`.

标量链珠轨迹 `R` 的 Rouse 模式 `X_p = sqrt(2/N) * Σ_j R_j c_p(j)`。 -/
def rouseMode (N : ℕ) (R : ℕ → ℝ) (p : ℕ) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) * ∑ j ∈ range N, R j * cosKernel N p j

/-- Center of mass of `N` beads: `R_cm = (1/N) Σ_j R_j`.

`N` 个链珠的质心 `R_cm = (1/N) Σ_j R_j`。 -/
def centerOfMass (N : ℕ) (R : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ range N, R j

/-- Rouse eigenvalue of mode `p`: `λ_p = 4 sin²(pπ/2N) = 2 - 2 cos(pπ/N)`.

Rouse 模式 `p` 的本征值 `λ_p = 4 sin²(pπ/2N) = 2 - 2 cos(pπ/N)`。 -/
def rouseEigenvalue (N p : ℕ) : ℝ :=
  4 * Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2

/-- Discrete Rouse dynamical operator with free-end (Neumann) boundary
conditions acting on bead-labelled scalar data:
`(A v)_j = 2 v_j - v_{j-1} - v_{j+1}`, with `v_{-1} = v_0` and
`v_N = v_{N-1}` (implemented by clamped indices).

作用在链珠标量数据上的自由端（Neumann）离散 Rouse 动力学算子：
`(A v)_j = 2 v_j - v_{j-1} - v_{j+1}`，其中 `v_{-1} = v_0`、`v_N = v_{N-1}`
（通过索引截断实现）。 -/
def rouseOp (N : ℕ) (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 * v j - v (j - 1) - v (min (j + 1) (N - 1))

/-! ### Chain statistics, amplitudes and relaxation data
    链统计、振幅与松弛数据 -/

/-- Harmonic-chain spring constant per Cartesian component,
`k = 3 k_B T / b²`.

每个笛卡尔分量的谐和链弹簧常数 `k = 3 k_B T / b²`。 -/
def springConstant (kB T b : ℝ) : ℝ :=
  3 * kB * T / b ^ 2

/-- Gaussian free-end chain position covariance in the anchored gauge:
`C_ij = b² min(i+1, j+1)` for bead indices `i, j = 0, …, N-1`.
This is the covariance of a freely jointed Gaussian chain with statistical
segment length `b` whose first bead sits at the origin; for internal modes
(`p ≥ 1`) the result is independent of this gauge choice.

锚定规范下自由端高斯链的位置协方差：
`C_ij = b² min(i+1, j+1)`，链珠指标 `i, j = 0, …, N-1`。
这是统计链段长度为 `b`、第一链珠位于原点的自由连接高斯链的协方差；
对内模（`p ≥ 1`），结果与该规范选择无关。 -/
def gaussianCovariance (b : ℝ) (N : ℕ) (i j : ℕ) : ℝ :=
  b ^ 2 * ((min (i + 1) (j + 1) : ℕ) : ℝ)

/-- Mean-square Rouse mode amplitude computed from a position covariance
`C`: `(2/N) Σ_i Σ_j c_p(i) c_p(j) C_ij`.

由位置协方差 `C` 计算的 Rouse 模式均方振幅：
`(2/N) Σ_i Σ_j c_p(i) c_p(j) C_ij`。 -/
def modeVariance (N : ℕ) (C : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  (2 / (N : ℝ)) *
    ∑ i ∈ range N, ∑ j ∈ range N, cosKernel N p i * cosKernel N p j * C i j

/-- Mode relaxation rate `1/τ_p = (12 k_B T / ζ b²) sin²(pπ/2N)`.

模式松弛速率 `1/τ_p = (12 k_B T / ζ b²) sin²(pπ/2N)`。 -/
def rouseRate (kB T ζ b : ℝ) (N p : ℕ) : ℝ :=
  (12 * kB * T / (ζ * b ^ 2)) *
    Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2

/-- Mode relaxation time `τ_p = 1 / (1/τ_p)`.

模式松弛时间 `τ_p = 1 / (1/τ_p)`。 -/
def rouseTau (kB T ζ b : ℝ) (N p : ℕ) : ℝ :=
  (rouseRate kB T ζ b N p)⁻¹

/-- Slowest internal mode time `τ_1`.

最慢内模时间 `τ_1`。 -/
def tauOne (kB T ζ b : ℝ) (N : ℕ) : ℝ :=
  rouseTau kB T ζ b N 1

/-! ### Ensemble average / 系综平均 -/

/-- A linear ensemble-average interface on real observables over a state
space `Ω`.  Linearity and normalization are explicit fields; no probability
measure is hidden.
在状态空间 `Ω` 上实值可观测量的线性系综平均接口。线性性与归一化是显式
字段；不隐藏任何概率测度。 -/
structure EnsembleAverage (Ω : Type*) where
  /-- The averaging functional. 平均泛函。 -/
  avg : (Ω → ℝ) → ℝ
  /-- Normalization: the constant observable `1` averages to `1`.
  归一化：常数可观测量 `1` 的平均为 `1`。 -/
  avg_const : ∀ c : ℝ, avg (fun _ => c) = c
  /-- Homogeneity: `avg (a * f) = a * avg f`.
  齐性：`avg (a * f) = a * avg f`。 -/
  avg_smul : ∀ (a : ℝ) (f : Ω → ℝ), avg (fun ω => a * f ω) = a * avg f
  /-- Additivity: `avg (f + g) = avg f + avg g`.
  可加性：`avg (f + g) = avg f + avg g`。 -/
  avg_add : ∀ f g : Ω → ℝ, avg (fun ω => f ω + g ω) = avg f + avg g

end

end Rouse
