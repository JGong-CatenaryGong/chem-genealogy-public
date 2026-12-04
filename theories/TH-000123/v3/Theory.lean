/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Root module.

  The artifact formalizes the four assertions of the theory card for a fixed
  finite microscopic state space with normalized probabilities:

  1. Boltzmann's microcanonical form `S = k_B log Ω` is the Gibbs entropy of the
     uniform distribution (`gibbsEntropy_uniform`).
  2. The Gibbs entropy `S_G = -k_B ∑ p_i log p_i` is used with the convention
     `0 log 0 = 0` (`entropyTerm`, `gibbsEntropy`).
  3. Among all normalized distributions on `Ω` states the Gibbs entropy is
     maximized at `p_i = 1/Ω`, uniquely, with value `k_B log Ω`
     (`gibbsEntropy_max_uniform`).
  4. Concavity `S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]` for `0 ≤ λ ≤ 1`
     (`gibbsEntropy_mix_ge`).

  The card's own scope restriction is respected: no continuum or quantum
  version is claimed, no dynamics, no temperature, and no identification of
  `S_G` with a measured thermodynamic entropy is asserted. The shared kernel
  module `ChemLean.Kernel.StatMech` is imported and instantiated: the
  canonical-ensemble Boltzmann probabilities of `DiscreteEnsemble` obey the
  bound (`ensemble_entropy_le`) and equality forces them to be uniform
  (`ensemble_entropy_eq_iff`), which is a purely mathematical instantiation of
  the card's Gibbs-entropy statement.

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，根模块。

  本工件形式化理论卡针对固定的有限微观状态空间与归一化概率的四条断言：

  1. Boltzmann 微正则形式 `S = k_B log Ω` 就是均匀分布的 Gibbs 熵
     （`gibbsEntropy_uniform`）。
  2. Gibbs 熵 `S_G = -k_B ∑ p_i log p_i` 采用约定 `0 log 0 = 0`
     （`entropyTerm`、`gibbsEntropy`）。
  3. 在 `Ω` 个状态上的所有归一化分布中，Gibbs 熵在 `p_i = 1/Ω` 处唯一取得
     最大值 `k_B log Ω`（`gibbsEntropy_max_uniform`）。
  4. 当 `0 ≤ λ ≤ 1` 时凹性 `S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]` 成立
     （`gibbsEntropy_mix_ge`）。

  工件遵守理论卡自身的适用范围限制：不声称连续或量子情形，不引入动力学与
  温度，也不声称 `S_G` 等于可测量的热力学熵。共享 kernel 模块
  `ChemLean.Kernel.StatMech` 被导入并实例化：`DiscreteEnsemble` 的正则系综
  Boltzmann 概率满足该上界（`ensemble_entropy_le`），且等号迫使它们为均匀
  分布（`ensemble_entropy_eq_iff`），这只是理论卡 Gibbs 熵陈述的纯数学实例。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
