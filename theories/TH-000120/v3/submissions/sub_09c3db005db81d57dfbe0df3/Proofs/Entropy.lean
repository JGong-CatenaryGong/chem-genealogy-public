/-
  Theory TH-000120 — RAOULT
  Proofs/Entropy.lean — 混合熵/Gibbs 的核心解析引理 / core analytic lemmas for mixing

  【中文】本模块证明 `∑ x_i ln x_i ≤ 0`（概率向量）及其严格版本，并把它们转写到
  `Mixture` 的 `∑ n_i ln x_i` 上。核心工具是 `Real.log_le_sub_one_of_pos`
  （`ln x ≤ x - 1`）与 `Real.log_lt_sub_one_of_pos`（`x ≠ 1` 时严格），
  再配合 `0 ≤ x_i ≤ 1`、`∑ x_i = 1`。

  [English] This module proves `∑ x_i ln x_i ≤ 0` for probability vectors, together with its
  strict version, and transfers them to `∑ n_i ln x_i` for a `Mixture`. The key tools are
  `Real.log_le_sub_one_of_pos` (`ln x ≤ x - 1`) and `Real.log_lt_sub_one_of_pos` (strict for
  `x ≠ 1`), combined with `0 ≤ x_i ≤ 1` and `∑ x_i = 1`.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Raoult

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- 【中文】概率向量 `x`（`x_i ≥ 0`、`∑ x_i = 1`）满足 `∑ x_i ln x_i ≤ 0`。
    [English] A probability vector `x` (`x_i ≥ 0`, `∑ x_i = 1`) satisfies
    `∑ x_i ln x_i ≤ 0`. -/
theorem sum_mul_log_nonpos (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ∑ i, x i * Real.log (x i) ≤ 0 := by
  -- Pointwise bound `x_i ln x_i ≤ x_i (x_i - 1)`, valid also at `x_i = 0`.
  have hterm : ∀ i, x i * Real.log (x i) ≤ x i * (x i - 1) := by
    intro i
    rcases (hx i).eq_or_lt with h0 | hpos
    · -- At `x_i = 0` both sides vanish (`0 ln 0 = 0`).
      simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
  have hsum_le : ∑ i, x i * Real.log (x i) ≤ ∑ i, x i * (x i - 1) :=
    Finset.sum_le_sum fun i _ => hterm i
  -- `∑ x_i (x_i - 1) = ∑ x_i^2 - 1`.
  have hquad : ∑ i, x i * (x i - 1) = ∑ i, x i ^ 2 - 1 := by
    have h1 : ∑ i, x i * (x i - 1) = ∑ i, (x i ^ 2 - x i) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_sub_distrib, hsum]
  -- `0 ≤ x_i ≤ 1` gives `x_i^2 ≤ x_i`, hence `∑ x_i^2 ≤ 1`.
  have hle1 : ∀ i, x i ≤ 1 := by
    intro i
    have hsingle : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
    linarith
  have hsqle : ∀ i, x i ^ 2 ≤ x i := by
    intro i
    nlinarith [hx i, hle1 i]
  have hsq : ∑ i, x i ^ 2 ≤ 1 := by
    calc ∑ i, x i ^ 2 ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => hsqle i
      _ = 1 := hsum
  linarith

/-- 【中文】若概率向量 `x` 有两个不同的正分量，则 `∑ x_i ln x_i < 0`。
    [English] If a probability vector `x` has two distinct positive components, then
    `∑ x_i ln x_i < 0`. -/
theorem sum_mul_log_neg (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (h2 : ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j) :
    ∑ i, x i * Real.log (x i) < 0 := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  -- Every component is at most 1.
  have hle1 : ∀ k, x k ≤ 1 := by
    intro k
    have hsingle : x k ≤ ∑ l, x l :=
      Finset.single_le_sum (f := x) (fun l _ => hx l) (Finset.mem_univ k)
    linarith
  have hi_lt : x i < 1 := by
    have hpair : x i + x j ≤ ∑ k, x k := by
      have hsub : ∑ k ∈ ({i, j} : Finset ι), x k ≤ ∑ k, x k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hx k)
      rwa [Finset.sum_pair hij] at hsub
    linarith
  have hj_lt : x j < 1 := by
    have hpair : x j + x i ≤ ∑ k, x k := by
      have hsub : ∑ k ∈ ({j, i} : Finset ι), x k ≤ ∑ k, x k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hx k)
      rwa [Finset.sum_pair (Ne.symm hij)] at hsub
    linarith
  -- Pointwise bound, strict at the component `i`.
  have hterm : ∀ k, x k * Real.log (x k) ≤ x k * (x k - 1) := by
    intro k
    rcases (hx k).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
  have hstrict : x i * Real.log (x i) < x i * (x i - 1) := by
    have hlog : Real.log (x i) < x i - 1 := Real.log_lt_sub_one_of_pos hi (ne_of_lt hi_lt)
    exact mul_lt_mul_of_pos_left hlog hi
  have hsum_lt : ∑ k, x k * Real.log (x k) < ∑ k, x k * (x k - 1) :=
    Finset.sum_lt_sum (fun k _ => hterm k) ⟨i, Finset.mem_univ i, hstrict⟩
  have hquad : ∑ k, x k * (x k - 1) = ∑ k, x k ^ 2 - 1 := by
    have h1 : ∑ k, x k * (x k - 1) = ∑ k, (x k ^ 2 - x k) := by
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, Finset.sum_sub_distrib, hsum]
  have hsqle : ∀ k, x k ^ 2 ≤ x k := by
    intro k
    nlinarith [hx k, hle1 k]
  have hsq : ∑ k, x k ^ 2 ≤ 1 := by
    calc ∑ k, x k ^ 2 ≤ ∑ k, x k := Finset.sum_le_sum fun k _ => hsqle k
      _ = 1 := hsum
  linarith

/-- 【中文】若概率向量只在单个分量 `k` 上非零，则 `∑ x_i ln x_i = 0`。
    [English] If a probability vector is nonzero at only one component `k`, then
    `∑ x_i ln x_i = 0`. -/
theorem sum_mul_log_eq_zero_of_single (x : ι → ℝ) (hsum : ∑ i, x i = 1) (k : ι)
    (hzero : ∀ i, i ≠ k → x i = 0) :
    ∑ i, x i * Real.log (x i) = 0 := by
  have hxk : x k = 1 := by
    have hsingle : ∑ i, x i = x k := by
      refine Finset.sum_eq_single k ?_ ?_
      · intro b _ hb
        rw [hzero b hb]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    linarith
  have hsingle_sum : ∑ i, x i * Real.log (x i) = x k * Real.log (x k) := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro b _ hb
      rw [hzero b hb]
      simp
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsingle_sum, hxk]
  simp

namespace Mixture

/-- 【中文】`∑ n_i ln x_i = (∑ n_j) · ∑ x_i ln x_i`，其中 `x_i = n_i / ∑ n_j`。
    [English] `∑ n_i ln x_i = (∑ n_j) · ∑ x_i ln x_i`, where `x_i = n_i / ∑ n_j`. -/
theorem sum_n_mul_log_eq (M : Mixture ι) :
    ∑ i, M.n i * Real.log (M.moleFraction i)
      = M.nTotal * ∑ i, M.moleFraction i * Real.log (M.moleFraction i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.n_eq_moleFraction_mul_nTotal i]
  ring

/-- 【中文】`∑ n_i ln x_i ≤ 0`（`0 ln 0 = 0` 由定义自动满足）。
    [English] `∑ n_i ln x_i ≤ 0` (the `0 ln 0 = 0` convention is automatic). -/
theorem sum_n_mul_log_moleFraction_nonpos (M : Mixture ι) :
    ∑ i, M.n i * Real.log (M.moleFraction i) ≤ 0 := by
  rw [M.sum_n_mul_log_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt M.nTotal_pos)
    (sum_mul_log_nonpos (fun i => M.moleFraction i) (fun i => M.moleFraction_nonneg i)
      M.moleFraction_sum)

/-- 【中文】若有两个不同组元的初始物质的量均非零，则 `∑ n_i ln x_i < 0`。
    [English] If two distinct components have positive initial amounts, then
    `∑ n_i ln x_i < 0`. -/
theorem sum_n_mul_log_moleFraction_neg (M : Mixture ι)
    (h2 : ∃ i j, i ≠ j ∧ 0 < M.n i ∧ 0 < M.n j) :
    ∑ i, M.n i * Real.log (M.moleFraction i) < 0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  have hx2 : ∃ i j, i ≠ j ∧ 0 < M.moleFraction i ∧ 0 < M.moleFraction j :=
    ⟨i, j, hij, div_pos hi M.nTotal_pos, div_pos hj M.nTotal_pos⟩
  rw [M.sum_n_mul_log_eq]
  exact mul_neg_of_pos_of_neg M.nTotal_pos
    (sum_mul_log_neg (fun i => M.moleFraction i) (fun i => M.moleFraction_nonneg i)
      M.moleFraction_sum hx2)

/-- 【中文】混合熵非负：`Δ_mix S = -R ∑ n_i ln x_i ≥ 0`。
    [English] Nonnegative entropy of mixing: `Δ_mix S = -R ∑ n_i ln x_i ≥ 0`. -/
theorem mixingEntropy_nonneg (M : Mixture ι) : 0 ≤ M.mixingEntropy := by
  unfold mixingEntropy
  have h := M.sum_n_mul_log_moleFraction_nonpos
  have hR := M.R_pos
  nlinarith

/-- 【中文】混合 Gibbs 自由能非正：`Δ_mix G = R T ∑ n_i ln x_i ≤ 0`。
    [English] Nonpositive Gibbs energy of mixing: `Δ_mix G = R T ∑ n_i ln x_i ≤ 0`. -/
theorem mixingGibbs_nonpos (M : Mixture ι) : M.mixingGibbs ≤ 0 := by
  unfold mixingGibbs
  have h := M.sum_n_mul_log_moleFraction_nonpos
  have hRT : 0 < M.R * M.T := mul_pos M.R_pos M.T_pos
  nlinarith

/-- 【中文】非退化混合（至少两个正物质的量）时混合熵严格为正。
    [English] For a nondegenerate mixture (at least two positive amounts) the entropy of
    mixing is strictly positive. -/
theorem mixingEntropy_pos_of_two (M : Mixture ι)
    (h2 : ∃ i j, i ≠ j ∧ 0 < M.n i ∧ 0 < M.n j) : 0 < M.mixingEntropy := by
  unfold mixingEntropy
  have h := M.sum_n_mul_log_moleFraction_neg h2
  have hR := M.R_pos
  nlinarith

/-- 【中文】非退化混合（至少两个正物质的量）时混合 Gibbs 自由能严格为负。
    [English] For a nondegenerate mixture (at least two positive amounts) the Gibbs energy
    of mixing is strictly negative. -/
theorem mixingGibbs_neg_of_two (M : Mixture ι)
    (h2 : ∃ i j, i ≠ j ∧ 0 < M.n i ∧ 0 < M.n j) : M.mixingGibbs < 0 := by
  unfold mixingGibbs
  have h := M.sum_n_mul_log_moleFraction_neg h2
  have hRT : 0 < M.R * M.T := mul_pos M.R_pos M.T_pos
  nlinarith

/-- 【中文】退化情形（只有一个组元具有正物质的量）混合熵为零。
    [English] In the degenerate case (only one component has positive amount) the entropy
    of mixing is zero. -/
theorem mixingEntropy_eq_zero_of_single (M : Mixture ι) (k : ι)
    (hzero : ∀ i, i ≠ k → M.n i = 0) : M.mixingEntropy = 0 := by
  have hxzero : ∀ i, i ≠ k → M.moleFraction i = 0 := by
    intro i hi
    simp [moleFraction, hzero i hi]
  have hsum : ∑ i, M.n i * Real.log (M.moleFraction i) = 0 := by
    rw [M.sum_n_mul_log_eq]
    rw [sum_mul_log_eq_zero_of_single (fun i => M.moleFraction i) M.moleFraction_sum k hxzero]
    simp
  unfold mixingEntropy
  rw [hsum]
  ring

/-- 【中文】退化情形下混合 Gibbs 自由能也为零。
    [English] In the degenerate case the Gibbs energy of mixing is also zero. -/
theorem mixingGibbs_eq_zero_of_single (M : Mixture ι) (k : ι)
    (hzero : ∀ i, i ≠ k → M.n i = 0) : M.mixingGibbs = 0 := by
  have hxzero : ∀ i, i ≠ k → M.moleFraction i = 0 := by
    intro i hi
    simp [moleFraction, hzero i hi]
  have hsum : ∑ i, M.n i * Real.log (M.moleFraction i) = 0 := by
    rw [M.sum_n_mul_log_eq]
    rw [sum_mul_log_eq_zero_of_single (fun i => M.moleFraction i) M.moleFraction_sum k hxzero]
    simp
  unfold mixingGibbs
  rw [hsum]
  ring

end Mixture

end Raoult
