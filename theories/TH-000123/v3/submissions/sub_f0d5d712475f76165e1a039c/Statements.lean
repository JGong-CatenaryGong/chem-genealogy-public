/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Statements module: the card's four assertions as machine-checked theorems.

  Mapping to the theory card:
  * Boltzmann microcanonical form `S = k_B log Ω`  → `gibbsEntropy_uniform`
  * Gibbs entropy `S_G = -k_B ∑ p_i log p_i` (with `0 log 0 = 0`) → `gibbsEntropy`
  * Maximum at `p_i = 1/Ω` with value `k_B log Ω`, uniquely → `gibbsEntropy_max_uniform`
    (plus `gibbsEntropy_le_boltzmann`, `gibbsEntropy_lt_boltzmann`,
    `gibbsEntropy_eq_boltzmann_iff`)
  * Concavity `S_G[λp+(1-λ)q] ≥ λS_G[p]+(1-λ)S_G[q]` → `gibbsEntropy_mix_ge`
  * Instantiation on the shared kernel canonical ensemble → `ensemble_entropy_le`

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，陈述模块：理论卡的四条断言
  作为机器可检验定理。

  与理论卡的映射：
  * Boltzmann 微正则形式 `S = k_B log Ω` → `gibbsEntropy_uniform`
  * Gibbs 熵 `S_G = -k_B ∑ p_i log p_i`（约定 `0 log 0 = 0`）→ `gibbsEntropy`
  * 在 `p_i = 1/Ω` 处取得最大值 `k_B log Ω` 且唯一 → `gibbsEntropy_max_uniform`
    （另有 `gibbsEntropy_le_boltzmann`、`gibbsEntropy_lt_boltzmann`、
    `gibbsEntropy_eq_boltzmann_iff`）
  * 凹性 `S_G[λp+(1-λ)q] ≥ λS_G[p]+(1-λ)S_G[q]` → `gibbsEntropy_mix_ge`
  * 在共享 kernel 正则系综上实例化 → `ensemble_entropy_le`
-/
import Proofs
import ChemLean.Kernel.StatMech

open scoped BigOperators

namespace Boltz

variable {ι : Type*} [Fintype ι]

/-! ### 1. Boltzmann's microcanonical formula -/

/-- **Boltzmann entropy from the uniform distribution.**
For a nonempty finite state space with `Ω = Fintype.card ι` microstates, the
Gibbs entropy of the uniform distribution `p_i = 1/Ω` equals `k_B log Ω`.

**由均匀分布得到 Boltzmann 熵。**
对非空有限状态空间（微观状态数 `Ω = Fintype.card ι`），均匀分布
`p_i = 1/Ω` 的 Gibbs 熵等于 `k_B log Ω`。
-/
theorem gibbsEntropy_uniform (kB : ℝ) [Nonempty ι] :
    gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hterm : ∀ i : ι, entropyTerm (uniformDist ι i) =
      (stateCount ι)⁻¹ * Real.log (stateCount ι) := by
    intro i
    exact entropyTerm_inv hΩ
  unfold gibbsEntropy shannonEntropy boltzmannEntropy
  congr 1
  calc ∑ i : ι, entropyTerm (uniformDist ι i)
      = ∑ _i : ι, ((stateCount ι)⁻¹ * Real.log (stateCount ι)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = stateCount ι * ((stateCount ι)⁻¹ * Real.log (stateCount ι)) := sum_const_univ _
    _ = Real.log (stateCount ι) := by
        field_simp

/-! ### 2. Maximum-entropy bound and its value -/

/-- **Gibbs entropy is bounded by the Boltzmann entropy.**
For any normalized distribution `p` on `Ω` states, `S_G[p] ≤ k_B log Ω`.

**Gibbs 熵被 Boltzmann 熵控制。**
对 `Ω` 个状态上的任意归一化分布 `p`，`S_G[p] ≤ k_B log Ω`。
-/
theorem gibbsEntropy_le_boltzmann {kB : ℝ} (hkB : 0 ≤ kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    gibbsEntropy kB p ≤ boltzmannEntropy kB (Fintype.card ι) := by
  unfold gibbsEntropy boltzmannEntropy
  exact mul_le_mul_of_nonneg_left (sum_entropyTerm_le_log hp hsum) hkB

/-- **Strict maximum-entropy bound.**
If some state carries probability different from `1/Ω`, the Gibbs entropy is
*strictly* below `k_B log Ω`.

**严格最大熵界。**
若某状态的概率不等于 `1/Ω`，则 Gibbs 熵*严格*小于 `k_B log Ω`。
-/
theorem gibbsEntropy_lt_boltzmann {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hne : ∃ i, p i ≠ (stateCount ι)⁻¹) :
    gibbsEntropy kB p < boltzmannEntropy kB (Fintype.card ι) := by
  unfold gibbsEntropy boltzmannEntropy
  exact mul_lt_mul_of_pos_left (sum_entropyTerm_lt_log hp hsum hne) hkB

/-- **Uniqueness of the maximizer.**
For a positive Boltzmann constant, the Gibbs entropy equals `k_B log Ω` exactly
for the uniform distribution `p_i = 1/Ω`.

**最大点的唯一性。**
当 Boltzmann 常数为正时，Gibbs 熵等于 `k_B log Ω` 当且仅当分布为均匀分布
`p_i = 1/Ω`。
-/
theorem gibbsEntropy_eq_boltzmann_iff {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (gibbsEntropy kB p = boltzmannEntropy kB (Fintype.card ι) ↔
      ∀ i, p i = (stateCount ι)⁻¹) := by
  unfold gibbsEntropy shannonEntropy boltzmannEntropy
  constructor
  · intro h
    exact (sum_entropyTerm_eq_log_iff hp hsum).mp (mul_left_cancel₀ hkB.ne' h)
  · intro h
    rw [(sum_entropyTerm_eq_log_iff hp hsum).mpr h]
    simp [stateCount]

/-- **Main result: the uniform distribution is the unique Gibbs-entropy maximizer.**
Among all normalized distributions on a finite state space with `Ω` states,
the Gibbs entropy is at most its value at the uniform distribution, equality
holds exactly at the uniform distribution, and that value is the Boltzmann
entropy `k_B log Ω`.

**主定理：均匀分布是 Gibbs 熵的唯一最大点。**
在 `Ω` 个状态的有限状态空间上的所有归一化分布中，Gibbs 熵不超过均匀分布
处的取值，等号成立当且仅当分布为均匀分布，而该取值正是 Boltzmann 熵
`k_B log Ω`。
-/
theorem gibbsEntropy_max_uniform {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    gibbsEntropy kB p ≤ gibbsEntropy kB (uniformDist ι) ∧
      (gibbsEntropy kB p = gibbsEntropy kB (uniformDist ι) ↔ p = uniformDist ι) ∧
      gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) := by
  have hval : gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) :=
    gibbsEntropy_uniform kB
  refine ⟨?_, ?_, hval⟩
  · rw [hval]
    exact gibbsEntropy_le_boltzmann hkB.le p hp hsum
  · rw [hval]
    constructor
    · intro h
      funext i
      have h' := (gibbsEntropy_eq_boltzmann_iff hkB p hp hsum).mp h i
      simpa [uniformDist, stateCount] using h'
    · intro h
      rw [h]
      exact hval

/-! ### 3. Concavity of the Gibbs entropy -/

/-- **Concavity in the probability distribution.**
For `λ ∈ [0,1]` and nonnegative `p`, `q`,
`S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]`.

**关于概率分布的凹性。**
对 `λ ∈ [0,1]` 与逐点非负的 `p`、`q`，
`S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]`。
-/
theorem gibbsEntropy_mix_ge {kB : ℝ} (hkB : 0 ≤ kB) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam * gibbsEntropy kB p + (1 - lam) * gibbsEntropy kB q ≤
      gibbsEntropy kB (fun i => lam * p i + (1 - lam) * q i) := by
  have hmix : ∀ i, lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i) ≤
      entropyTerm (lam * p i + (1 - lam) * q i) :=
    fun i => entropyTerm_mix (hp i) (hq i) hlam0 hlam1
  have hsum : ∑ i, (lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i)) ≤
      ∑ i, entropyTerm (lam * p i + (1 - lam) * q i) :=
    Finset.sum_le_sum fun i _ => hmix i
  have hdist : ∑ i, (lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i)) =
      lam * (∑ i, entropyTerm (p i)) + (1 - lam) * (∑ i, entropyTerm (q i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hdist] at hsum
  have hscale : kB * (lam * (∑ i, entropyTerm (p i)) +
      (1 - lam) * (∑ i, entropyTerm (q i))) ≤
      kB * (∑ i, entropyTerm (lam * p i + (1 - lam) * q i)) :=
    mul_le_mul_of_nonneg_left hsum hkB
  unfold gibbsEntropy shannonEntropy
  nlinarith [hscale]

/-! ### 4. Instantiation on the shared kernel canonical ensemble -/

/-- **Kernel bridge: the canonical-ensemble entropy obeys the bound.**
For any `ChemLean.Kernel.DiscreteEnsemble` on `Ω` states (positive degeneracies,
positive inverse temperature), the Gibbs entropy of its normalized Boltzmann
probabilities is at most `k_B log Ω`.

**Kernel 桥接：正则系综熵满足该上界。**
对任意 `Ω` 个状态上的 `ChemLean.Kernel.DiscreteEnsemble`（正简并度、正逆温度），
其归一化 Boltzmann 概率的 Gibbs 熵不超过 `k_B log Ω`。
-/
theorem ensemble_entropy_le (E : ChemLean.Kernel.DiscreteEnsemble ι) {kB : ℝ}
    (hkB : 0 < kB) :
    gibbsEntropy kB E.prob ≤ boltzmannEntropy kB (Fintype.card ι) := by
  haveI : Nonempty ι := E.nonempty
  exact gibbsEntropy_le_boltzmann hkB.le E.prob (fun i => (E.prob_pos i).le) E.sum_prob_eq_one

/-- **Kernel bridge: equality forces the canonical ensemble to be uniform.**
For the kernel canonical ensemble, its Gibbs entropy reaches `k_B log Ω` exactly
when all Boltzmann probabilities equal `1/Ω`.

**Kernel 桥接：等号迫使正则系综为均匀分布。**
对 kernel 正则系综，其 Gibbs 熵达到 `k_B log Ω` 当且仅当所有 Boltzmann 概率
都等于 `1/Ω`。
-/
theorem ensemble_entropy_eq_iff (E : ChemLean.Kernel.DiscreteEnsemble ι) {kB : ℝ}
    (hkB : 0 < kB) :
    (gibbsEntropy kB E.prob = boltzmannEntropy kB (Fintype.card ι) ↔
      ∀ i, E.prob i = (stateCount ι)⁻¹) := by
  haveI : Nonempty ι := E.nonempty
  exact gibbsEntropy_eq_boltzmann_iff hkB E.prob (fun i => (E.prob_pos i).le)
    E.sum_prob_eq_one

/-! ### 5. Non-triviality witnesses -/

/-- A concrete two-state distribution used as a non-triviality witness. -/
noncomputable def twoState : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- A concrete point mass at the first of two states. -/
noncomputable def diracZero : Fin 2 → ℝ := ![1, 0]

/-- A concrete point mass at the second of two states. -/
noncomputable def diracOne : Fin 2 → ℝ := ![0, 1]

/-- **Non-triviality: the two-state uniform value is positive.**
The Boltzmann entropy of a two-state microcanonical ensemble is `k_B log 2`, which
is strictly positive for `k_B > 0`; hence the maximum-entropy statement is not
vacuous.

**非平凡性：二态均匀分布取值严格为正。**
二态微正则系综的 Boltzmann 熵为 `k_B log 2`，在 `k_B > 0` 时严格为正，故
最大熵陈述并非空谈。
-/
theorem nontriviality_uniform_two {kB : ℝ} (hkB : 0 < kB) :
    gibbsEntropy kB (uniformDist (Fin 2)) = kB * Real.log 2 ∧
      0 < gibbsEntropy kB (uniformDist (Fin 2)) := by
  have h : gibbsEntropy kB (uniformDist (Fin 2)) = boltzmannEntropy kB (Fintype.card (Fin 2)) :=
    gibbsEntropy_uniform kB
  have h2 : boltzmannEntropy kB (Fintype.card (Fin 2)) = kB * Real.log 2 := by
    unfold boltzmannEntropy
    rw [Fintype.card_fin]
    norm_num
  refine ⟨h.trans h2, ?_⟩
  rw [h.trans h2]
  exact mul_pos hkB (Real.log_pos (by norm_num))

/-- **Non-triviality: the uniform distribution really is a probability vector.**
The hypotheses of the main theorem (`0 ≤ p_i`, `∑ p_i = 1`) are satisfiable at
`Ω = 2`, so the statement is not vacuous.

**非平凡性：均匀分布确实是概率向量。**
主定理的假设（`0 ≤ p_i`、`∑ p_i = 1`）在 `Ω = 2` 时可满足，故陈述并非空谈。
-/
theorem nontriviality_uniform_is_prob :
    (∀ i : Fin 2, 0 ≤ uniformDist (Fin 2) i) ∧ ∑ i, uniformDist (Fin 2) i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [uniformDist, Fintype.card_fin]
  · rw [Fin.sum_univ_two]
    norm_num [uniformDist, Fintype.card_fin]

/-- **Non-triviality: the bound is attained strictly at the uniform point.**
The non-uniform two-state distribution `(1/4, 3/4)` has Gibbs entropy strictly
below the uniform value, so the uniqueness part of the main theorem carries
content.

**非平凡性：上界在均匀点处严格取得。**
非均匀二态分布 `(1/4, 3/4)` 的 Gibbs 熵严格低于均匀分布处的取值，因此主定理
的唯一性部分具有实质内容。
-/
theorem nontriviality_two_state_strict {kB : ℝ} (hkB : 0 < kB) :
    gibbsEntropy kB twoState < gibbsEntropy kB (uniformDist (Fin 2)) := by
  have hval : gibbsEntropy kB (uniformDist (Fin 2)) =
      boltzmannEntropy kB (Fintype.card (Fin 2)) := gibbsEntropy_uniform kB
  rw [hval]
  refine gibbsEntropy_lt_boltzmann hkB twoState ?_ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [twoState]
  · rw [Fin.sum_univ_two]
    norm_num [twoState]
  · refine ⟨0, ?_⟩
    norm_num [twoState, stateCount]

/-- **Non-triviality: the concavity inequality is strict at a concrete mixing.**
Mixing the two point masses with `λ = 1/2` yields the uniform distribution, whose
Gibbs entropy is `log 2 > 0`, while both point masses have Gibbs entropy `0`.

**非平凡性：凹性不等式在具体混合处是严格的。**
以 `λ = 1/2` 混合两个点质量得到均匀分布，其 Gibbs 熵为 `log 2 > 0`，而两个
点质量的 Gibbs 熵均为 `0`。
-/
theorem nontriviality_mix_strict :
    (1 / 2) * gibbsEntropy 1 diracZero + (1 / 2) * gibbsEntropy 1 diracOne <
      gibbsEntropy 1 (fun i => (1 / 2) * diracZero i + (1 / 2) * diracOne i) := by
  have h1 : gibbsEntropy 1 diracZero = 0 := by
    simp [gibbsEntropy, shannonEntropy, entropyTerm, diracZero, Fin.sum_univ_two]
  have h2 : gibbsEntropy 1 diracOne = 0 := by
    simp [gibbsEntropy, shannonEntropy, entropyTerm, diracOne, Fin.sum_univ_two]
  have hfun : (fun i : Fin 2 => (1 / 2) * diracZero i + (1 / 2) * diracOne i) =
      uniformDist (Fin 2) := by
    funext i
    fin_cases i <;> norm_num [diracZero, diracOne, uniformDist]
  have h3 : gibbsEntropy 1 (fun i : Fin 2 => (1 / 2) * diracZero i + (1 / 2) * diracOne i) =
      Real.log 2 := by
    rw [hfun]
    have h := gibbsEntropy_uniform (ι := Fin 2) (kB := 1)
    simpa [boltzmannEntropy, Fintype.card_fin] using h
  rw [h1, h2, h3]
  norm_num
  exact Real.log_pos (by norm_num)

end Boltz
