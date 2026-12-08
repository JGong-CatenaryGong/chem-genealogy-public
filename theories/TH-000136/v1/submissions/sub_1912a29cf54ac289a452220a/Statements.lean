/-
  Rouse Normal Modes and Relaxation Spectrum — main statements.
  Rouse 简正模与松弛谱 — 主陈述。

  This file states and proves the main theorems exposed by the artifact:
  * `rouse_normal_mode_spectrum` — diagonalization into orthogonal cosine modes
    with eigenvalues `λ_p = 4 sin²(pπ/2N)`;
  * `rouse_mode_amplitude` — exact mean-square mode amplitude
    `b² / (4 sin²(pπ/2N))`;
  * `rouse_mode_rate` — the relaxation rate is the spectral stiffness `k λ_p / ζ`;
  * `rouse_mode_tau` — the card's explicit `τ_p` formula;
  * `rouse_mode_autocorrelation` — exponential ensemble autocorrelation with the
    exact amplitude and relaxation time;
  * `rouse_slowest_internal_time` — `τ_1` is the slowest internal time;
  * `rouse_tau_one_asymptotic` — the quadratic chain-length scaling of `τ_1`;
  * `rouse_zero_mode_centerOfMass` — the `p = 0` mode is the center of mass.

  本文件陈述并证明工件公开的主定理：余弦正交模对角化、精确均方振幅、
  谱刚度给出的松弛速率、卡片显式 `τ_p` 公式、指数系综自相关、`τ_1` 为最慢
  内模、`τ_1` 的二次链长标度，以及 `p = 0` 模的质心解释。
-/
import Proofs

set_option maxHeartbeats 800000

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

/-! ### Diagonalization / 对角化 -/

/-- **Rouse normal-mode spectrum.** For a free-end chain with `N` beads and
`1 ≤ p ≤ N-1`, the cosine mode `c_p(j) = cos(pπ(j+1/2)/N)` is an eigenvector
of the discrete Rouse (Neumann) operator with eigenvalue
`λ_p = 4 sin²(pπ/2N)`; it has squared norm `N/2` and is orthogonal to every
other internal cosine mode.

**Rouse 简正模谱。** 对 `N` 个链珠的自由端链与 `1 ≤ p ≤ N-1`，余弦模式
`c_p(j) = cos(pπ(j+1/2)/N)` 是离散 Rouse（Neumann）算子的本征向量，本征值
为 `λ_p = 4 sin²(pπ/2N)`；其范数平方为 `N/2`，且与任意其他内模正交。 -/
theorem rouse_normal_mode_spectrum (N p : ℕ) (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N) :
    (∀ j, j < N → rouseOp N (cosKernel N p) j = rouseEigenvalue N p * cosKernel N p j) ∧
    (∑ j ∈ range N, cosKernel N p j * cosKernel N p j = (N : ℝ) / 2) ∧
    (∀ q, 1 ≤ q → q < N → q ≠ p →
      ∑ j ∈ range N, cosKernel N p j * cosKernel N q j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact rouseOp_cosKernel N p hN hpN j hj
  · exact cosKernel_inner_self_pos N p hN (by omega) hpN
  · intro q hq0 hqN hqp
    exact cosKernel_inner_offdiag N p q hN hpN hqN (Ne.symm hqp)

/-! ### Amplitude and relaxation rate / 振幅与松弛速率 -/

/-- **Exact mean-square mode amplitude.** For the Gaussian free-end chain with
statistical segment length `b` and `1 ≤ p ≤ N-1`,
`⟨|X_p|²⟩ = b² / (4 sin²(pπ/2N))`.

**精确均方模式振幅。** 对统计链段长度为 `b` 的高斯自由端链与
`1 ≤ p ≤ N-1`，`⟨|X_p|²⟩ = b² / (4 sin²(pπ/2N))`。 -/
theorem rouse_mode_amplitude (N : ℕ) (b : ℝ) (p : ℕ)
    (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N) :
    modeVariance N (gaussianCovariance b N) p =
      b ^ 2 / (4 * Real.sin (((p : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2) := by
  exact modeVariance_gaussian N b p hN (by omega) hpN

/-- **Spectral origin of the relaxation rate.** The free-draining mode rate is
the spectral stiffness divided by the monomer friction,
`1/τ_p = k λ_p / ζ` with `k = 3 k_B T / b²`.

**松弛速率的谱来源。** 自由排水模式速率为谱刚度除以单体摩擦，
`1/τ_p = k λ_p / ζ`，其中 `k = 3 k_B T / b²`。 -/
theorem rouse_mode_rate (kB T ζ b : ℝ) (N p : ℕ) (hb : 0 < b) (hζ : 0 < ζ) :
    rouseRate kB T ζ b N p = springConstant kB T b * rouseEigenvalue N p / ζ :=
  rouseRate_eq_spectral kB T ζ b N p (ne_of_gt hb) (ne_of_gt hζ)

/-- **Explicit relaxation time.** For `1 ≤ p ≤ N-1` and positive `k_B, T, ζ, b`,
`τ_p = ζ b² / (12 k_B T sin²(pπ/2N))`.

**显式松弛时间。** 对 `1 ≤ p ≤ N-1` 及正的 `k_B, T, ζ, b`，
`τ_p = ζ b² / (12 k_B T sin²(pπ/2N))`。 -/
theorem rouse_mode_tau (kB T ζ b : ℝ) (N p : ℕ)
    (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N)
    (hb : 0 < b) (hζ : 0 < ζ) (hkB : 0 < kB) (hT : 0 < T) :
    rouseTau kB T ζ b N p =
      ζ * b ^ 2 / (12 * kB * T *
        Real.sin (((p : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2) := by
  exact rouseTau_eq_formula kB T ζ b N p (ne_of_gt hb) (ne_of_gt hζ)
    (ne_of_gt hkB) (ne_of_gt hT) (sin_theta_pos N p hN (by omega) hpN)

/-! ### Exponential autocorrelation / 指数自相关 -/

/-- **Mode autocorrelation law.** Let `E` be a linear ensemble average over
paths, `X` the initial mode amplitude and `X_t` the free-draining mode path
satisfying `dX_p/dt = -X_p/τ_p`. If the initial second moment equals the
Gaussian-chain amplitude, then for every `t`,
`⟨X_p(t) X_p(0)⟩ = [b²/(4 sin²(pπ/2N))] exp(-t/τ_p)`.

**模式自相关律。** 设 `E` 为路径上的线性系综平均，`X` 为初始模式振幅，
`X_t` 为满足 `dX_p/dt = -X_p/τ_p` 的自由排水模式路径。若初始二阶矩等于
高斯链振幅，则对任意 `t`，
`⟨X_p(t) X_p(0)⟩ = [b²/(4 sin²(pπ/2N))] exp(-t/τ_p)`。 -/
theorem rouse_mode_autocorrelation {Ω : Type*} (E : EnsembleAverage Ω)
    (kB T ζ b : ℝ) (N p : ℕ) (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N)
    (hτ : 0 < rouseTau kB T ζ b N p)
    (X : Ω → ℝ) (Xt : ℝ → Ω → ℝ)
    (hvar : E.avg (fun ω => X ω * X ω) =
      modeVariance N (gaussianCovariance b N) p)
    (hode : ∀ ω t, HasDerivAt (fun s : ℝ => Xt s ω)
      (-(1 / rouseTau kB T ζ b N p) * Xt t ω) t)
    (h0 : ∀ ω, Xt 0 ω = X ω) (t : ℝ) :
    E.avg (fun ω => Xt t ω * X ω) =
      b ^ 2 / (4 * Real.sin (((p : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2) *
        Real.exp (-t / rouseTau kB T ζ b N p) := by
  have hbase := mode_autocorrelation_exponential E (ne_of_gt hτ) X Xt hode h0 t
  rw [hvar] at hbase
  rw [hbase, rouse_mode_amplitude N b p hN hp0 hpN]

/-! ### Slowest mode and chain-length scaling / 最慢模与链长标度 -/

/-- **The slowest internal time is `τ_1`.** For `1 ≤ p ≤ N-1`,
`τ_p ≤ τ_1`.

**最慢内模时间为 `τ_1`。** 对 `1 ≤ p ≤ N-1`，`τ_p ≤ τ_1`。 -/
theorem rouse_slowest_internal_time (kB T ζ b : ℝ) (N p : ℕ)
    (hkB : 0 < kB) (hT : 0 < T) (hζ : 0 < ζ) (hb : 0 < b)
    (hN : 0 < N) (hp0 : 1 ≤ p) (hpN : p < N) :
    rouseTau kB T ζ b N p ≤ rouseTau kB T ζ b N 1 :=
  tau_one_slowest kB T ζ b N p hkB hT hζ hb hN hp0 hpN

/-- **Quadratic chain-length scaling.** As `N → ∞`,
`τ_1 / N² → ζ b² / (3 π² k_B T)`.

**二次链长标度。** 当 `N → ∞` 时，`τ_1 / N² → ζ b² / (3 π² k_B T)`。 -/
theorem rouse_tau_one_asymptotic (kB T ζ b : ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hζ : 0 < ζ) (hb : 0 < b) :
    Filter.Tendsto (fun N : ℕ => tauOne kB T ζ b N / (N : ℝ) ^ 2) Filter.atTop
      (nhds (ζ * b ^ 2 / (3 * Real.pi ^ 2 * kB * T))) :=
  tauOne_asymptotic kB T ζ b hkB hT hζ hb

/-! ### Center of mass / 质心 -/

/-- **The `p = 0` mode is the center of mass.** `X_0 = sqrt(2N) R_cm`.

**`p = 0` 模即质心。** `X_0 = sqrt(2N) R_cm`。 -/
theorem rouse_zero_mode_centerOfMass (N : ℕ) (hN : 0 < N) (R : ℕ → ℝ) :
    rouseMode N R 0 = Real.sqrt (2 * (N : ℝ)) * centerOfMass N R :=
  rouseMode_zero_centerOfMass N hN R

/-! ### Non-triviality checks / 非平凡性检查 -/

/-- Concrete amplitude at `N = 2`, `p = 1`: `⟨|X_1|²⟩ = b²/2`.
`N = 2, p = 1` 的具体振幅：`⟨|X_1|²⟩ = b²/2`。 -/
theorem amplitude_two_beads (b : ℝ) :
    modeVariance 2 (gaussianCovariance b 2) 1 = b ^ 2 / 2 := by
  rw [modeVariance_gaussian 2 b 1 (by norm_num) (by norm_num) (by norm_num)]
  have harg : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
  rw [harg, Real.sin_pi_div_four, div_pow]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h2]

/-- Concrete eigenvalue at `N = 2`, `p = 1`: `λ_1 = 2`.
`N = 2, p = 1` 的具体本征值：`λ_1 = 2`。 -/
theorem eigenvalue_two_beads : rouseEigenvalue 2 1 = 2 := by
  unfold rouseEigenvalue
  have harg : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
  rw [harg, Real.sin_pi_div_four, div_pow]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h2]

/-- Concrete eigen-relation at `N = 2`, `p = 1`.
`N = 2, p = 1` 的具体本征关系。 -/
theorem eigen_two_beads (j : ℕ) (hj : j < 2) :
    rouseOp 2 (cosKernel 2 1) j = 2 * cosKernel 2 1 j := by
  have h := rouseOp_cosKernel 2 1 (by norm_num) (by norm_num) j hj
  rwa [eigenvalue_two_beads] at h

/-- Concrete relaxation time at `N = 2`, `p = 1`: `τ_1 = ζ b²/(6 k_B T)`.
`N = 2, p = 1` 的具体松弛时间：`τ_1 = ζ b²/(6 k_B T)`。 -/
theorem tau_two_beads (kB T ζ b : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hζ : 0 < ζ)
    (hb : 0 < b) :
    rouseTau kB T ζ b 2 1 = ζ * b ^ 2 / (6 * kB * T) := by
  have hsin0 : Real.sin (((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ))) ≠ 0 := by
    have harg : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
    rw [harg]
    have hpos : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      positivity
    exact ne_of_gt hpos
  rw [rouseTau_eq_formula kB T ζ b 2 1 (ne_of_gt hb) (ne_of_gt hζ) (ne_of_gt hkB)
    (ne_of_gt hT) hsin0]
  have harg : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
  rw [harg, Real.sin_pi_div_four, div_pow]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h2]

end
end Rouse
