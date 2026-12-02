/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Proofs.Entropy: the entropy identities and the maximum-Gibbs-entropy
  characterization of the canonical ensemble.

  Contents:
  * `ln p_i = -β E_i - ln Z` and the identity
    `-∑ p_i ln p_i = ln Z + β U`, hence `S = k_B(ln Z + β U)
    = -k_B ∑ p_i ln p_i`;
  * the Gibbs/Kullback-Leibler inequality
    `∑ q_i ln(q_i/p_i) ≥ 0` for any probability vector `q`, proved with
    `Real.log_le_sub_one_of_pos` termwise;
  * the identity `KL(q‖p) = G(p) - G(q)` for `q` with the same mean
    energy, and its equality case `KL = 0 ↔ q = p`;
  * the unique-maximization theorem: the canonical distribution uniquely
    maximizes `-∑ q_i ln q_i` subject to `∑ q_i = 1` and
    `∑ q_i E_i = U`.

  The finite index type removes all convergence hypotheses.  The mean
  energy constraint is the card's `∑_i p_i E_i = U`; the canonical `p` is
  proved admissible separately.  No physical bridge premise is introduced.
-/
import Proofs.Basic

set_option maxHeartbeats 800000

namespace CANON

open scoped BigOperators

namespace Ensemble

variable {ι : Type*} [Fintype ι]

/-! ## Entropy of the canonical distribution -/

theorem gibbsEntropy_eq_neg_sum (C : Ensemble ι) (b : ℝ) :
    C.gibbsEntropy b =
      -∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := rfl

/-- `ln p_i = -β E_i - ln Z`. -/
theorem log_probAt_eq (C : Ensemble ι) (b : ℝ) (i : ι) :
    Real.log (C.probAt b i) =
      -(b * C.energy i) - Real.log (C.partitionAt b) := by
  rw [probAt, Real.log_div (ne_of_gt (Real.exp_pos _))
    (ne_of_gt (C.partitionAt_pos b)), Real.log_exp]

/-- `-∑ p_i ln p_i = ln Z + β U`. -/
theorem gibbsEntropy_eq_log_add (C : Ensemble ι) (b : ℝ) :
    C.gibbsEntropy b = Real.log (C.partitionAt b) + b * C.meanEnergyAt b := by
  unfold gibbsEntropy gibbsEntropyOf
  have hterm : ∀ i : ι, C.probAt b i * Real.log (C.probAt b i) =
      C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
    intro i
    rw [C.log_probAt_eq b i]
  calc -∑ i : ι, C.probAt b i * Real.log (C.probAt b i)
      = -∑ i : ι, C.probAt b i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
        rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    _ = Real.log (C.partitionAt b) + b * C.meanEnergyAt b := by
        have hsplit : ∀ i : ι,
            C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
              -(b * (C.probAt b i * C.energy i)) -
                Real.log (C.partitionAt b) * C.probAt b i := by
          intro i
          ring
        rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, C.sum_probAt]
        unfold meanEnergyAt
        ring

/-- `S = k_B(ln Z + β U)`. -/
theorem thermoEntropyAt_eq (C : Ensemble ι) (kB b : ℝ) :
    C.thermoEntropyAt kB b = kB * C.gibbsEntropy b := by
  unfold thermoEntropyAt
  rw [C.gibbsEntropy_eq_log_add]

/-- `S = -k_B ∑ p_i ln p_i`. -/
theorem thermoEntropy_eq_neg_sum (C : Ensemble ι) (kB b : ℝ) :
    C.thermoEntropyAt kB b =
      -kB * ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
  rw [C.thermoEntropyAt_eq, C.gibbsEntropy_eq_neg_sum]
  ring

/-! ## Gibbs' inequality and the maximum-entropy characterization -/

/-- The Kullback-Leibler form `∑ q_i ln(q_i/p_i)` of the canonical
    probabilities. -/
noncomputable def klDiv (C : Ensemble ι) (b : ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * Real.log (q i / C.probAt b i)

/-- For any probability vector `q`, `q_i log(q_i/p_i) ≥ q_i - p_i`;
    this is the termwise Gibbs inequality. -/
theorem log_div_prob_le (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (i : ι) :
    q i - C.probAt b i ≤ q i * Real.log (q i / C.probAt b i) := by
  have hp := C.probAt_pos b i
  by_cases hq : q i = 0
  · simp only [hq, zero_mul, zero_sub]
    exact neg_nonpos.mpr (le_of_lt hp)
  · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
    have hratio : 0 < C.probAt b i / q i := div_pos hp hqpos
    have hlog := Real.log_le_sub_one_of_pos hratio
    have hmul : q i * Real.log (C.probAt b i / q i) ≤
        q i * (C.probAt b i / q i - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hqpos)
    have hqp : q i * (C.probAt b i / q i - 1) = C.probAt b i - q i := by
      field_simp [ne_of_gt hqpos]
    rw [hqp] at hmul
    have hlog_eq : q i * Real.log (q i / C.probAt b i) =
        -q i * Real.log (C.probAt b i / q i) := by
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hp),
        Real.log_div (ne_of_gt hp) (ne_of_gt hqpos)]
      ring
    rw [hlog_eq]
    linarith

/-- Strict form of the termwise Gibbs inequality when `q_i ≠ p_i`. -/
theorem log_div_prob_lt (C : Ensemble ι) (b : ℝ) {q : ι → ℝ} (i : ι)
    (hqpos : 0 < q i) (hne : q i ≠ C.probAt b i) :
    q i - C.probAt b i < q i * Real.log (q i / C.probAt b i) := by
  have hp := C.probAt_pos b i
  have hratio : 0 < C.probAt b i / q i := div_pos hp hqpos
  have hratio_ne : C.probAt b i / q i ≠ 1 := by
    intro h
    have hpq : C.probAt b i = q i := by
      field_simp [ne_of_gt hqpos] at h
      linarith
    exact hne hpq.symm
  have hlog := Real.log_lt_sub_one_of_pos hratio hratio_ne
  have hmul : q i * Real.log (C.probAt b i / q i) <
      q i * (C.probAt b i / q i - 1) :=
    mul_lt_mul_of_pos_left hlog hqpos
  have hqp : q i * (C.probAt b i / q i - 1) = C.probAt b i - q i := by
    field_simp [ne_of_gt hqpos]
  rw [hqp] at hmul
  have hlog_eq : q i * Real.log (q i / C.probAt b i) =
      -q i * Real.log (C.probAt b i / q i) := by
    rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hp),
      Real.log_div (ne_of_gt hp) (ne_of_gt hqpos)]
    ring
  rw [hlog_eq]
  linarith

/-- `KL(q‖p) ≥ 0` for every probability vector `q`. -/
theorem klDiv_nonneg (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    0 ≤ C.klDiv b q := by
  unfold klDiv
  have hle : ∑ i : ι, (q i - C.probAt b i) ≤
      ∑ i : ι, q i * Real.log (q i / C.probAt b i) :=
    Finset.sum_le_sum (fun i _ => C.log_div_prob_le b hq0 i)
  have hsum : ∑ i : ι, (q i - C.probAt b i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, C.sum_probAt]
    ring
  linarith

/-- For a probability vector with the canonical mean energy,
    `∑ q_i ln p_i = ∑ p_i ln p_i`. -/
theorem sum_q_log_prob_eq (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    ∑ i : ι, q i * Real.log (C.probAt b i) =
      ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
  have hq : ∑ i : ι, q i *
        (-(b * C.energy i) - Real.log (C.partitionAt b)) =
      -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := by
    have hsplit : ∀ i : ι,
        q i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
          -(b * (q i * C.energy i)) - Real.log (C.partitionAt b) * q i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hq1, hm]
    ring
  have hp : ∑ i : ι, C.probAt b i *
        (-(b * C.energy i) - Real.log (C.partitionAt b)) =
      -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := by
    have hsplit : ∀ i : ι,
        C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
          -(b * (C.probAt b i * C.energy i)) -
            Real.log (C.partitionAt b) * C.probAt b i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, C.sum_probAt]
    unfold meanEnergyAt
    ring
  calc ∑ i : ι, q i * Real.log (C.probAt b i)
      = ∑ i : ι, q i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.log_probAt_eq b i]
    _ = -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := hq
    _ = ∑ i : ι, C.probAt b i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := hp.symm
    _ = ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.log_probAt_eq b i]

/-- `KL(q‖p) = G(p) - G(q)` when `q` is normalized with the canonical
    mean energy. -/
theorem klDiv_eq_gibbsEntropy_sub (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    C.klDiv b q = C.gibbsEntropy b - gibbsEntropyOf q := by
  unfold klDiv
  have hterm : ∀ i : ι, q i * Real.log (q i / C.probAt b i) =
      q i * Real.log (q i) - q i * Real.log (C.probAt b i) := by
    intro i
    by_cases hq : q i = 0
    · simp [hq]
    · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt (C.probAt_pos b i))]
      ring
  calc ∑ i : ι, q i * Real.log (q i / C.probAt b i)
      = ∑ i : ι,
          (q i * Real.log (q i) - q i * Real.log (C.probAt b i)) := by
        exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i : ι, q i * Real.log (q i) -
          ∑ i : ι, q i * Real.log (C.probAt b i) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ i : ι, q i * Real.log (q i) -
          ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
        rw [C.sum_q_log_prob_eq b hq1 hm]
    _ = C.gibbsEntropy b - gibbsEntropyOf q := by
        unfold gibbsEntropy gibbsEntropyOf
        ring

/-- `KL(q‖p) = 0` exactly when `q` is the canonical distribution. -/
theorem klDiv_eq_zero_iff (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    C.klDiv b q = 0 ↔ q = C.probAt b := by
  constructor
  · intro hkl
    unfold klDiv at hkl
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ q i * Real.log (q i / C.probAt b i) - (q i - C.probAt b i) := by
      intro i _
      linarith [C.log_div_prob_le b hq0 i]
    have hsum_diff : ∑ i : ι,
        (q i * Real.log (q i / C.probAt b i) -
          (q i - C.probAt b i)) = 0 := by
      rw [Finset.sum_sub_distrib, hkl, Finset.sum_sub_distrib, hq1,
        C.sum_probAt]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_diff
    funext i
    have hi := hzero i (Finset.mem_univ i)
    by_cases hq : q i = 0
    · have hp := C.probAt_pos b i
      have hpi : C.probAt b i = 0 := by
        simpa [hq] using hi
      linarith
    · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
      by_contra hne
      have hlt := C.log_div_prob_lt b i hqpos hne
      linarith
  · intro hq
    rw [hq]
    unfold klDiv
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (ne_of_gt (C.probAt_pos b i))]
    simp

/-- Maximum-entropy inequality: every probability vector with the
    canonical mean energy has Gibbs entropy at most that of the canonical
    distribution. -/
theorem gibbsEntropy_le_canonical (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    gibbsEntropyOf q ≤ C.gibbsEntropy b := by
  have hkl := C.klDiv_nonneg b hq0 hq1
  rw [C.klDiv_eq_gibbsEntropy_sub b hq0 hq1 hm] at hkl
  linarith

/-- Equality case: if a probability vector with the canonical mean energy
    attains the canonical entropy, it is the canonical distribution. -/
theorem eq_probAt_of_gibbsEntropy_eq (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b)
    (heq : gibbsEntropyOf q = C.gibbsEntropy b) :
    q = C.probAt b := by
  have hkl0 : C.klDiv b q = 0 := by
    rw [C.klDiv_eq_gibbsEntropy_sub b hq0 hq1 hm, ← heq]
    ring
  exact (C.klDiv_eq_zero_iff b hq0 hq1).mp hkl0

/-- The canonical probabilities are admissible: positive, normalized, and
    of mean energy `U`. -/
theorem canonical_admissible (C : Ensemble ι) :
    (∀ i, 0 ≤ C.probAt C.beta i) ∧
      (∑ i : ι, C.probAt C.beta i = 1) ∧
      (∑ i : ι, C.probAt C.beta i * C.energy i = C.meanEnergyAt C.beta) :=
  ⟨fun i => C.probAt_nonneg C.beta i, C.sum_probAt C.beta, rfl⟩

/-- The canonical ensemble uniquely maximizes the Gibbs entropy subject to
    normalization `∑ q_i = 1` and the mean-energy constraint
    `∑ q_i E_i = U`.  This is the card's maximum-entropy characterization,
    with the inequality and the equality case combined. -/
theorem canonical_maximizes_gibbsEntropy (C : Ensemble ι) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt C.beta) :
    gibbsEntropyOf q ≤ C.gibbsEntropy C.beta ∧
      (gibbsEntropyOf q = C.gibbsEntropy C.beta ↔ q = C.probAt C.beta) := by
  constructor
  · exact C.gibbsEntropy_le_canonical C.beta hq0 hq1 hm
  · constructor
    · intro heq
      exact C.eq_probAt_of_gibbsEntropy_eq C.beta hq0 hq1 hm heq
    · intro hq
      rw [hq]
      rfl

end Ensemble

end CANON
