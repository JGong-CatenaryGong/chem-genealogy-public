/-
  Theory TH-000120 — RAOULT
  Proofs/Mixing.lean — 混合热力学的显式形式 / structure-free mixing thermodynamics

  【中文】本模块给出不依赖 `Mixture` 结构的显式混合热力学陈述（解包定理）：
  对 `n_i ≥ 0`、`∑ n_i > 0`，
  `Δ_mix S = -R ∑ n_i ln (n_i / ∑ n_j) ≥ 0`，`Δ_mix G = R T ∑ n_i ln (n_i / ∑ n_j) ≤ 0`；
  当至少两个组元有正物质的量时，两不等式严格。它们直接由 `Proofs/Entropy.lean`
  的解析引理得到，不经过任何额外模型假设。

  [English] This module gives structure-free explicit mixing statements (unpacking
  theorems): for `n_i ≥ 0`, `∑ n_i > 0`,
  `Δ_mix S = -R ∑ n_i ln (n_i / ∑ n_j) ≥ 0` and
  `Δ_mix G = R T ∑ n_i ln (n_i / ∑ n_j) ≤ 0`; both inequalities are strict when at least two
  components have positive amounts. They follow directly from the analytic lemmas in
  `Proofs/Entropy.lean`, with no additional model assumption.
-/
import Definitions
import Proofs.Entropy

namespace Raoult

open scoped BigOperators

/-- 【中文】混合热力学的显式（结构无关）形式：对 `n_i ≥ 0`、`∑ n_i > 0`，
`Δ_mix S = -R ∑ n_i ln (n_i / ∑ n_j) ≥ 0` 且 `Δ_mix G = R T ∑ n_i ln (n_i / ∑ n_j) ≤ 0`。
    [English] Structure-free form of mixing thermodynamics: for `n_i ≥ 0`, `∑ n_i > 0`,
    `Δ_mix S = -R ∑ n_i ln (n_i / ∑ n_j) ≥ 0` and
    `Δ_mix G = R T ∑ n_i ln (n_i / ∑ n_j) ≤ 0`. -/
theorem mixingLaws_explicit {ι : Type*} [Fintype ι] (n : ι → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hn : ∀ i, 0 ≤ n i) (hN : 0 < ∑ i, n i) :
    0 ≤ -R * ∑ i, n i * Real.log (n i / (∑ j, n j)) ∧
    R * T * ∑ i, n i * Real.log (n i / (∑ j, n j)) ≤ 0 := by
  let M : Mixture ι :=
    { R := R
      T := T
      p := 1
      n := n
      R_pos := hR
      T_pos := hT
      p_pos := one_pos
      n_nonneg := hn
      n_total_pos := hN }
  exact ⟨by simpa [M, Mixture.mixingEntropy, Mixture.moleFraction, Mixture.nTotal]
            using M.mixingEntropy_nonneg,
         by simpa [M, Mixture.mixingGibbs, Mixture.moleFraction, Mixture.nTotal]
            using M.mixingGibbs_nonpos⟩

/-- 【中文】显式的非退化严格性：至少两个组元有正物质的量时，`Δ_mix S > 0`、`Δ_mix G < 0`。
    [English] Explicit nondegenerate strictness: with at least two positive amounts,
    `Δ_mix S > 0` and `Δ_mix G < 0`. -/
theorem mixingLaws_explicit_strict {ι : Type*} [Fintype ι] (n : ι → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hn : ∀ i, 0 ≤ n i) (hN : 0 < ∑ i, n i)
    (h2 : ∃ i j, i ≠ j ∧ 0 < n i ∧ 0 < n j) :
    0 < -R * ∑ i, n i * Real.log (n i / (∑ j, n j)) ∧
    R * T * ∑ i, n i * Real.log (n i / (∑ j, n j)) < 0 := by
  let M : Mixture ι :=
    { R := R
      T := T
      p := 1
      n := n
      R_pos := hR
      T_pos := hT
      p_pos := one_pos
      n_nonneg := hn
      n_total_pos := hN }
  exact ⟨by simpa [M, Mixture.mixingEntropy, Mixture.moleFraction, Mixture.nTotal]
            using M.mixingEntropy_pos_of_two h2,
         by simpa [M, Mixture.mixingGibbs, Mixture.moleFraction, Mixture.nTotal]
            using M.mixingGibbs_neg_of_two h2⟩

end Raoult
