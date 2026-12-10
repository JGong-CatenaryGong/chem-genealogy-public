/-
  Theory TH-000069 — Coupled-Cluster Intermediate Normalization
  Root module.

  The card states that the coupled-cluster exponential ansatz has unit overlap
  with its reference determinant even though the full correlated wavefunction
  is not ordinarily normalized to unity, and that this intermediate
  normalization fixes the reference coefficient and simplifies the projected
  energy and amplitude equations.  This artifact formalises the card's objects
  and claims:

  * the excited-determinant subspace `CCNORM.excitedSpace` (the orthogonal
    complement of `Φ₀`) and the rank-raising condition
    `CCNORM.IsExcitationOperator`, which is closed under finite sums so that
    excitation-truncated cluster operators `T̂ = T̂₁ + ⋯ + T̂_n` are covered;
  * the coupled-cluster wavefunction `Ψ_CC = e^{T̂} Φ₀` and the intermediate
    normalization `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`
    (`CCNORM.ClusterSystem.referenceOverlap_eq_one`,
    `CCNORM.referenceOverlap_excitationSum_eq_one`), obtained by pushing the
    inner product through the absolutely convergent exponential series, where
    only the `k = 0` term survives;
  * the exact norm identity `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖Ψ_CC - Φ₀‖²`
    (`CCNORM.ClusterSystem.selfOverlap_eq_one_add`,
    `CCNORM.norm_sq_ccWavefunction`), so that `Ψ_CC` is normalized exactly when
    it equals `Φ₀` (`CCNORM.norm_sq_ccWavefunction_eq_one_iff`), together with
    the explicit single-excitation witness showing `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`
    for a nonzero excited determinant `v ⟂ Φ₀`
    (`CCNORM.selfOverlap_rankOne_eq`, `CCNORM.selfOverlap_rankOne_ne_one`);
  * the phase convention `⟨c₁ Φ₀|e^{T̂}|c₂ Φ₀⟩ = conj c₁ · c₂`, which equals `1`
    for a consistent global rephasing (`CCNORM.overlap_phase_general`,
    `CCNORM.referenceOverlap_phase`).

  The formalisation is restricted to the normalization convention.  The state
  space is an arbitrary complete inner product space over `ℂ`; the vanishing of
  the reference moments `⟨Φ₀|T̂^k|Φ₀⟩` for `k ≥ 1` is carried as an explicit
  structure field (it is the card's own premise) and is derived for cluster
  operators whose terms generate at least one excitation.  Nothing is claimed
  about the projected energy formula, the amplitude equations, or the accuracy
  of coupled-cluster theory for real molecules.

  理论卡 TH-000069 —— 耦合簇中间归一化，根模块。

  理论卡指出：耦合簇指数拟设与参考行列式的重叠恒为 1，尽管完整相关波函数通常
  并非归一化到 1；这种中间归一化固定了参考组态系数，并简化了投影能量方程与振幅
  方程。本工件形式化卡片的对象与结论：

  * 激发行列式子空间 `CCNORM.excitedSpace`（`Φ₀` 的正交补）与升激发级次条件
    `CCNORM.IsExcitationOperator`，后者对有限和封闭，从而覆盖按激发级次截断的
    簇算符 `T̂ = T̂₁ + ⋯ + T̂_n`；
  * 耦合簇波函数 `Ψ_CC = e^{T̂} Φ₀` 与中间归一化
    `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`
    （`CCNORM.ClusterSystem.referenceOverlap_eq_one`、
    `CCNORM.referenceOverlap_excitationSum_eq_one`），证明方法是把内积推过绝对
    收敛的指数级数，其中只有 `k = 0` 项留存；
  * 精确范数恒等式 `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖Ψ_CC - Φ₀‖²`
    （`CCNORM.ClusterSystem.selfOverlap_eq_one_add`、
    `CCNORM.norm_sq_ccWavefunction`），因此波函数恰好在等于 `Φ₀` 时归一化
    （`CCNORM.norm_sq_ccWavefunction_eq_one_iff`），并给出显式单激发见证：对
    非零激发行列式 `v ⟂ Φ₀` 有 `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`
    （`CCNORM.selfOverlap_rankOne_eq`、`CCNORM.selfOverlap_rankOne_ne_one`）；
  * 相位约定 `⟨c₁ Φ₀|e^{T̂}|c₂ Φ₀⟩ = conj c₁ · c₂`，在一致的整体相位变换下等于
    `1`（`CCNORM.overlap_phase_general`、`CCNORM.referenceOverlap_phase`）。

  形式化限于归一化约定。态空间取任意完备的复内积空间；参考矩
  `⟨Φ₀|T̂^k|Φ₀⟩`（`k ≥ 1`）的消失作为显式结构字段保留（这正是卡片自身的前提），
  并对每一项至少产生一个激发的簇算符给出推导。本工件不声称任何关于投影能量公式、
  振幅方程或耦合簇理论对真实分子精度的结论。
-/
import Definitions
import Proofs
import Statements
