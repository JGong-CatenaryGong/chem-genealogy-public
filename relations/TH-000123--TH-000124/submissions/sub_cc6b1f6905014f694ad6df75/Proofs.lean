/-
  Relation artifact — bridge proofs.

  This module proves the technical lemmas that identify the left entropy
  functional with the right entropy functional on the mapped canonical
  distribution, together with the composition of the left maximum-entropy bound
  with the right canonical ensemble and the degeneration to the uniform
  (microcanonical) case.

  本模块证明把左侧熵泛函与右侧熵泛函在映射后的正则分布上等同起来的技术引理，
  以及左侧最大熵界与右侧正则系综的组合、退化到均匀（微正则）情形的结论。
-/
import Definitions

open scoped BigOperators

namespace ChemRelation

/-! ## The left entropy as `-k_B ∑ p log p` -/

/-- The left Gibbs entropy, written in the right artifact's convention
`-∑ q log q` (no factor of `k_B` inside the sum).

    左侧 Gibbs 熵用右工件的写法 `-∑ q log q` 表示（`k_B` 留在求和号外）。-/
theorem gibbsEntropy_eq_neg_sum {ι : Type*} [Fintype ι] (kB : ℝ) (p : ι → ℝ) :
    Boltz.gibbsEntropy kB p = -kB * ∑ i : ι, p i * Real.log (p i) := by
  have h : (∑ i : ι, Boltz.entropyTerm (p i)) =
      -∑ i : ι, p i * Real.log (p i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => zeroLogConvention_agrees (p i))
  unfold Boltz.gibbsEntropy Boltz.shannonEntropy
  rw [h]
  ring

/-- The left Gibbs entropy is `k_B` times the right artifact's Gibbs entropy
`CANON.gibbsEntropyOf`.  This is the definitional bridge between the two
normalizations of the same functional.

    左侧 Gibbs 熵等于 `k_B` 乘以右工件的 Gibbs 熵 `CANON.gibbsEntropyOf`；
    这是同一泛函两种归一化之间的定义性桥。-/
theorem gibbsEntropy_eq_kB_mul_gibbsEntropyOf {ι : Type*} [Fintype ι] (kB : ℝ)
    (q : ι → ℝ) :
    Boltz.gibbsEntropy kB q = kB * CANON.gibbsEntropyOf q := by
  rw [gibbsEntropy_eq_neg_sum]
  unfold CANON.gibbsEntropyOf
  ring

/-! ## The main entropy agreement -/

/-- The right thermodynamic entropy in the form `k_B (ln Z + β U)`.

    右侧热力学熵的 `k_B (ln Z + β U)` 形式。-/
theorem rightEntropy_eq_log_add {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι)
    (kB : ℝ) :
    rightEntropy C kB =
      kB * (Real.log (C.partitionAt C.beta) + C.beta * C.meanEnergyAt C.beta) := by
  unfold rightEntropy
  rw [CANON.Ensemble.thermoEntropyAt_eq, CANON.Ensemble.gibbsEntropy_eq_log_add]

/-- **Main bridge identity.**  On the mapped state the left Gibbs entropy and the
right thermodynamic entropy are the same real number: both equal
`-k_B ∑_i p_i log p_i` for the canonical probabilities `p_i = e^{-βE_i}/Z`.

    **主桥恒等式。** 在映射后的状态上，左侧 Gibbs 熵与右侧热力学熵是同一个实数：
    两者都等于正则概率 `p_i = e^{-βE_i}/Z` 的 `-k_B ∑_i p_i log p_i`。-/
theorem entropy_agreement {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (kB : ℝ) :
    leftEntropy C kB = rightEntropy C kB := by
  unfold leftEntropy rightEntropy canonicalProb
  rw [gibbsEntropy_eq_neg_sum]
  exact (CANON.Ensemble.thermoEntropy_eq_neg_sum C kB C.beta).symm

/-- The left entropy of the canonical distribution is `k_B` times the right
artifact's canonical Gibbs entropy.

    正则分布处的左侧熵等于 `k_B` 乘以右工件的正则 Gibbs 熵。-/
theorem leftEntropy_eq_kB_mul_canonical {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι)
    (kB : ℝ) :
    leftEntropy C kB = kB * C.gibbsEntropy C.beta := by
  unfold leftEntropy canonicalProb
  exact gibbsEntropy_eq_kB_mul_gibbsEntropyOf kB (C.probAt C.beta)

/-! ## Composing the left bound with the right canonical ensemble -/

/-- The left maximum-entropy bound applies to the mapped canonical distribution:
its Gibbs entropy is at most the Boltzmann entropy `k_B log Ω`.

    左侧最大熵界适用于映射后的正则分布：其 Gibbs 熵不超过 Boltzmann 熵
    `k_B log Ω`。-/
theorem leftEntropy_le_boltzmann {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι)
    {kB : ℝ} (hkB : 0 < kB) :
    leftEntropy C kB ≤ Boltz.boltzmannEntropy kB (Fintype.card ι) := by
  haveI : Nonempty ι := C.nonempty
  unfold leftEntropy canonicalProb
  exact Boltz.gibbsEntropy_le_boltzmann hkB.le (C.probAt C.beta)
    (fun i => (C.probAt_pos C.beta i).le) (C.sum_probAt C.beta)

/-- **Conditional composition of the two maximum-entropy results.**  For any
probability vector `q` that is admissible for the right maximum-entropy problem
(normalized, nonnegative, and of the canonical mean energy), both bounds hold
simultaneously: the left absolute bound `G(q) ≤ k_B log Ω` and the right
energy-constrained bound `G(q) ≤ G(p_canonical)`.

    **两个最大熵结果的组合。** 对任何满足右最大熵问题约束（归一、非负、且平均
    能量等于正则平均能量）的概率向量 `q`，两个界同时成立：左侧的绝对界
    `G(q) ≤ k_B log Ω` 与右侧固定能量约束下的界 `G(q) ≤ G(p_正则)`。-/
theorem composed_entropy_bounds {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι)
    {kB : ℝ} (hkB : 0 < kB) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (hm : ∑ i, q i * C.energy i = C.meanEnergyAt C.beta) :
    Boltz.gibbsEntropy kB q ≤ Boltz.gibbsEntropy kB (C.probAt C.beta) ∧
      Boltz.gibbsEntropy kB q ≤ Boltz.boltzmannEntropy kB (Fintype.card ι) := by
  haveI : Nonempty ι := C.nonempty
  constructor
  · rw [gibbsEntropy_eq_kB_mul_gibbsEntropyOf, gibbsEntropy_eq_kB_mul_gibbsEntropyOf]
    exact mul_le_mul_of_nonneg_left
      (CANON.Ensemble.canonical_maximizes_gibbsEntropy C hq0 hq1 hm).1 hkB.le
  · exact Boltz.gibbsEntropy_le_boltzmann hkB.le q hq0 hq1

/-- **Distinguishability when the bridge premise fails.**  If `q` is admissible
for the right maximum-entropy problem but is not the canonical distribution,
then its left Gibbs entropy is *strictly* below the right thermodynamic entropy
of the canonical state.  Hence the two entropies are distinguishable precisely
by the failure of the premise `q = p_canonical`.

    **桥前提失效时的可区分性。** 若 `q` 满足右最大熵问题的约束但不是正则分布，
    则其左侧 Gibbs 熵严格小于正则状态的右侧热力学熵。故两者恰好可由前提
    `q = p_正则` 失效来区分。-/
theorem strict_entropy_of_ne_canonical {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι)
    {kB : ℝ} (hkB : 0 < kB) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (hm : ∑ i, q i * C.energy i = C.meanEnergyAt C.beta)
    (hne : q ≠ C.probAt C.beta) :
    Boltz.gibbsEntropy kB q < Boltz.gibbsEntropy kB (C.probAt C.beta) := by
  have hmax := CANON.Ensemble.canonical_maximizes_gibbsEntropy C hq0 hq1 hm
  have hle : Boltz.gibbsEntropy kB q ≤ Boltz.gibbsEntropy kB (C.probAt C.beta) := by
    rw [gibbsEntropy_eq_kB_mul_gibbsEntropyOf, gibbsEntropy_eq_kB_mul_gibbsEntropyOf]
    exact mul_le_mul_of_nonneg_left hmax.1 hkB.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hne
  have hcancel : CANON.gibbsEntropyOf q = C.gibbsEntropy C.beta := by
    have h := heq
    rw [gibbsEntropy_eq_kB_mul_gibbsEntropyOf,
      gibbsEntropy_eq_kB_mul_gibbsEntropyOf] at h
    exact mul_left_cancel₀ (ne_of_gt hkB) h
  exact hmax.2.mp hcancel

/-! ## Degeneration to the uniform (microcanonical) state -/

/-- For an ensemble with constant energy levels, the partition function is
`Ω * exp(-βE)`.

    能级恒定时，配分函数为 `Ω * exp(-βE)`。-/
theorem partitionAt_of_energy_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : CANON.Ensemble ι) (E : ℝ) (hE : ∀ i, C.energy i = E) (b : ℝ) :
    C.partitionAt b = (Fintype.card ι : ℝ) * Real.exp (-(b * E)) := by
  unfold CANON.Ensemble.partitionAt
  calc ∑ i : ι, Real.exp (-(b * C.energy i))
      = ∑ _i : ι, Real.exp (-(b * E)) :=
        Finset.sum_congr rfl (fun i _ => by rw [hE i])
    _ = (Fintype.card ι : ℝ) * Real.exp (-(b * E)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For an ensemble with constant energy levels, the canonical distribution is
the uniform distribution for every inverse temperature.  This is the exact
degeneration of the right canonical ensemble to the left microcanonical
(uniform) state.

    能级恒定时，对任意逆温度，正则分布都是均匀分布；这是右侧正则系综精确退化
    为左侧微正则（均匀）状态的情形。-/
theorem probAt_eq_uniform_of_energy_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : CANON.Ensemble ι) (E : ℝ) (hE : ∀ i, C.energy i = E) (b : ℝ) :
    C.probAt b = Boltz.uniformDist ι := by
  funext i
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ι)
  have hexp : Real.exp (-(b * E)) ≠ 0 := Real.exp_ne_zero _
  unfold CANON.Ensemble.probAt Boltz.uniformDist
  rw [hE i, partitionAt_of_energy_const C E hE b]
  field_simp [hcard, hexp]

/-- **Regime coincidence.**  For constant energy levels both entropies equal the
left Boltzmann entropy `k_B log Ω`; the left maximum-entropy value is attained
by the right canonical state.

    **区域重合。** 能级恒定时，两个熵都等于左侧 Boltzmann 熵 `k_B log Ω`；
    左侧的最大熵值由右侧正则状态取到。-/
theorem entropy_eq_boltzmann_of_energy_const {ι : Type*} [Fintype ι]
    (C : CANON.Ensemble ι) (E : ℝ) (hE : ∀ i, C.energy i = E) {kB : ℝ} (hkB : 0 < kB) :
    leftEntropy C kB = Boltz.boltzmannEntropy kB (Fintype.card ι) ∧
      rightEntropy C kB = Boltz.boltzmannEntropy kB (Fintype.card ι) := by
  haveI : Nonempty ι := C.nonempty
  have hprob : canonicalProb C = Boltz.uniformDist ι :=
    probAt_eq_uniform_of_energy_const C E hE C.beta
  have hleft : leftEntropy C kB = Boltz.boltzmannEntropy kB (Fintype.card ι) := by
    unfold leftEntropy
    rw [hprob]
    exact Boltz.gibbsEntropy_uniform kB
  exact ⟨hleft, (entropy_agreement C kB).symm.trans hleft⟩

/-- **Equivalence of the two maximizer criteria in the flat-energy regime.**  When
all energy levels coincide, the left uniqueness criterion `G(q) = k_B log Ω`
and the right canonical-distribution criterion `q = p_canonical` select exactly
the same probability vectors.

    **平坦能级情形下两个最大化判据等价。** 当所有能级重合时，左侧唯一性判据
    `G(q) = k_B log Ω` 与右侧正则分布判据 `q = p_正则` 恰好选出同一批概率向量。-/
theorem maximizer_iff_flat {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (E : ℝ)
    (hE : ∀ i, C.energy i = E) {kB : ℝ} (hkB : 0 < kB) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    (Boltz.gibbsEntropy kB q = Boltz.boltzmannEntropy kB (Fintype.card ι) ↔
      q = canonicalProb C) := by
  haveI : Nonempty ι := C.nonempty
  have huni : canonicalProb C = Boltz.uniformDist ι :=
    probAt_eq_uniform_of_energy_const C E hE C.beta
  rw [Boltz.gibbsEntropy_eq_boltzmann_iff hkB q hq0 hq1, huni]
  constructor
  · intro h
    funext i
    simpa [Boltz.uniformDist, Boltz.stateCount] using h i
  · intro h i
    rw [h]
    simp [Boltz.uniformDist, Boltz.stateCount]

end ChemRelation
