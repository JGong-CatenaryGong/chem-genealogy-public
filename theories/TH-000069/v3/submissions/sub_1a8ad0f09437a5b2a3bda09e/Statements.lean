/-
  Theory TH-000069 — Coupled-Cluster Intermediate Normalization
  Public statements module.

  The model data are fixed in `Definitions.lean`: the excited-determinant
  subspace `CCNORM.excitedSpace`, the excitation (rank-raising) condition
  `CCNORM.IsExcitationOperator`, the single-excitation cluster term
  `CCNORM.rankOneExcitation`, the coupled-cluster setup `CCNORM.ClusterSystem`
  (normalized reference determinant `Φ₀`, cluster operator `T̂`, vanishing
  reference moments `⟨Φ₀|T̂^k|Φ₀⟩ = 0` for `k ≥ 1`), and the wavefunction
  `Ψ_CC = e^{T̂} Φ₀` (`CCNORM.ClusterSystem.ccWavefunction`) with its reference
  coefficient `CCNORM.ClusterSystem.referenceOverlap` and full normalization
  integral `CCNORM.ClusterSystem.selfOverlap`.  The public results are:

  * `CCNORM.ClusterSystem.referenceOverlap_eq_one`: intermediate normalization,
    `⟨Φ₀|e^{T̂}|Φ₀⟩ = 1` for every setup;
  * `CCNORM.referenceOverlap_excitationSum_eq_one`: the same conclusion for an
    excitation-truncated cluster operator `T̂ = Σ_{i ∈ s} T̂_i`;
  * `CCNORM.ClusterSystem.selfOverlap_eq_one_add` and
    `CCNORM.norm_sq_ccWavefunction`:
    `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖Ψ_CC - Φ₀‖²`;
  * `CCNORM.norm_sq_ccWavefunction_eq_one_iff`: the wavefunction is normalized
    exactly when it equals the reference determinant;
  * `CCNORM.selfOverlap_rankOne_eq` and `CCNORM.selfOverlap_rankOne_ne_one`: a
    nonzero excited determinant makes `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`;
  * `CCNORM.overlap_phase_general` and `CCNORM.referenceOverlap_phase`: the
    phase convention of the reference coefficient;
  * `CCNORM.projected_eq_of_intermediate_normalization`: the denominator of a
    projected expectation value is removed by intermediate normalization.

  The results concern the normalization convention only.  They do not derive
  the projected energy formula, they do not formalize the amplitude equations,
  and they do not assert that a particular molecule is well described by a
  coupled-cluster wavefunction.

  理论卡 TH-000069 —— 耦合簇中间归一化，公开陈述模块。

  模型数据由 `Definitions.lean` 固定：激发行列式子空间 `CCNORM.excitedSpace`、
  激发（升激发级次）条件 `CCNORM.IsExcitationOperator`、单激发簇算符项
  `CCNORM.rankOneExcitation`、耦合簇设定 `CCNORM.ClusterSystem`（归一化参考行列式
  `Φ₀`、簇算符 `T̂`、`k ≥ 1` 时消失的参考矩 `⟨Φ₀|T̂^k|Φ₀⟩ = 0`），以及波函数
  `Ψ_CC = e^{T̂} Φ₀`（`CCNORM.ClusterSystem.ccWavefunction`）及其参考系数
  `CCNORM.ClusterSystem.referenceOverlap` 与完整归一化积分
  `CCNORM.ClusterSystem.selfOverlap`。公开结果为：

  * `CCNORM.ClusterSystem.referenceOverlap_eq_one`：中间归一化，对任意设定有
    `⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`；
  * `CCNORM.referenceOverlap_excitationSum_eq_one`：对按激发级次截断的簇算符
    `T̂ = Σ_{i ∈ s} T̂_i` 得到同样结论；
  * `CCNORM.ClusterSystem.selfOverlap_eq_one_add` 与
    `CCNORM.norm_sq_ccWavefunction`：`⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖Ψ_CC - Φ₀‖²`；
  * `CCNORM.norm_sq_ccWavefunction_eq_one_iff`：波函数恰好在等于参考行列式时
    归一化；
  * `CCNORM.selfOverlap_rankOne_eq` 与 `CCNORM.selfOverlap_rankOne_ne_one`：
    非零激发行列式使 `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`；
  * `CCNORM.overlap_phase_general` 与 `CCNORM.referenceOverlap_phase`：参考系数
    的相位约定；
  * `CCNORM.projected_eq_of_intermediate_normalization`：中间归一化消去投影期望值
    的分母。

  这些结果只涉及归一化约定。它们不推导投影能量公式，不形式化振幅方程，也不断言
  某个具体分子可由耦合簇波函数良好描述。
-/
import Proofs
