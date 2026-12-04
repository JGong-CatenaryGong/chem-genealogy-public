/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Definitions module.

  All objects formalized here are those declared by the theory card:
  a normalized discrete distribution on a finite microstate space, the Gibbs
  entropy `S_G = -k_B ∑ p_i log p_i` with the convention `0 log 0 = 0`, the
  uniform distribution `p_i = 1/Ω`, and the Boltzmann entropy `S = k_B log Ω`.
  Nothing else (no dynamics, no temperature, no Hamiltonian) is introduced.

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，定义模块。

  这里形式化的对象全部来自理论卡：有限微观状态空间上的归一化离散分布、
  取约定 `0 log 0 = 0` 的 Gibbs 熵 `S_G = -k_B ∑ p_i log p_i`、均匀分布
  `p_i = 1/Ω` 以及 Boltzmann 熵 `S = k_B log Ω`。不引入动力学、温度或
  Hamiltonian 等额外结构。
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Boltz

/-- The Gibbs entropy summand `-p log p`.

Mathlib's `Real.negMulLog x = -x * Real.log x` automatically implements the
convention `0 log 0 = 0`, because `Real.log 0 = 0` and hence
`Real.negMulLog 0 = 0`. We keep a dedicated name so that every appearance of
the card's convention in the artifact is visible.

Gibbs 熵的被加项 `-p log p`。

Mathlib 的 `Real.negMulLog x = -x * Real.log x` 自动实现约定 `0 log 0 = 0`：
`Real.log 0 = 0`，故 `Real.negMulLog 0 = 0`。这里保留专用名字，使工件中
理论卡约定的每一次出现都可见。
-/
noncomputable def entropyTerm (x : ℝ) : ℝ := Real.negMulLog x

/-- Gibbs entropy in units of Boltzmann's constant: `S_G / k_B = -∑_i p_i log p_i`.

Gibbs 熵除以 Boltzmann 常数：`S_G / k_B = -∑_i p_i log p_i`。
-/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, entropyTerm (p i)

/-- Gibbs entropy `S_G = -k_B ∑_i p_i log p_i` of a discrete distribution `p`.

离散分布 `p` 的 Gibbs 熵 `S_G = -k_B ∑_i p_i log p_i`。
-/
noncomputable def gibbsEntropy (kB : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  kB * shannonEntropy p

/-- Boltzmann entropy `S = k_B log Ω` for `Ω` accessible microstates.

`Ω` 个可及微观状态下的 Boltzmann 熵 `S = k_B log Ω`。
-/
noncomputable def boltzmannEntropy (kB : ℝ) (Ω : ℕ) : ℝ :=
  kB * Real.log (Ω : ℝ)

/-- The microcanonical uniform distribution `p_i = 1/Ω` on a finite state space,
where `Ω = Fintype.card ι`.

有限状态空间上的微正则均匀分布 `p_i = 1/Ω`，其中 `Ω = Fintype.card ι`。
-/
noncomputable def uniformDist (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ => ((Fintype.card ι : ℝ))⁻¹

/-- Number of accessible microstates `Ω` of a finite state space, as a real number.

有限状态空间的可及微观状态数 `Ω`（实数形式）。
-/
noncomputable def stateCount (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

/-- Pointwise entropy deficit
`d_i = (1 - Ω p_i) - (-Ω p_i log (Ω p_i))`.

It is the Gibbs-inequality slack at state `i`: it is nonnegative for every
`p_i ≥ 0`, and it vanishes exactly when `p_i = 1/Ω`. Summing the deficits
yields `Ω (log Ω - S_G/k_B)`, which is the quantitative content of the
maximum-entropy statement.

逐点熵亏空 `d_i = (1 - Ω p_i) - (-Ω p_i log (Ω p_i))`。

它是状态 `i` 处的 Gibbs 不等式松弛量：对任意 `p_i ≥ 0` 非负，且恰在
`p_i = 1/Ω` 时为零。亏空求和给出 `Ω (log Ω - S_G/k_B)`，即最大熵
陈述的定量内容。
-/
noncomputable def entropyDeficit {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) : ℝ :=
  (1 - stateCount ι * p i) - entropyTerm (stateCount ι * p i)

end Boltz
