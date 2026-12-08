/-
  Freely Rotating Chain — correlation-sum lemmas (TH-000133).

  【中文】本模块证明自由旋转链的核心有限和恒等式。关键步骤是：
  1. 把键取向双重和按“距离”重排，边界项由 `sum_range_reflect` 计数；
  2. 得到精确的有限链求和
     `∑_{i<N}∑_{j<N} μ^{|i-j|} = N + 2∑_{k=1}^{N-1}(N-k) μ^k`；
  3. 用几何级数恒等式化简为
     `N(1+μ)/(1-μ) - 2μ(1-μ^N)/(1-μ)²`。

  【English】This module proves the core finite-sum identities of the freely
  rotating chain.  The key steps are:
  1. rearrange the bond-orientation double sum by distance, with the boundary
     terms counted via `sum_range_reflect`;
  2. obtain the exact finite-chain sum
     `∑_{i<N}∑_{j<N} μ^{|i-j|} = N + 2∑_{k=1}^{N-1}(N-k) μ^k`;
  3. simplify with the geometric-series identity to
     `N(1+μ)/(1-μ) - 2μ(1-μ^N)/(1-μ)²`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace FRC

/-! ### Auxiliary weighted sums / 辅助加权和 -/

/-- 【中文】辅助加权和 `∑_{k=0}^{N-1}(N-k) μ^k`。
它与导出定义 `weightedCorrelationSum` 相差 `N`：
`weightedCorrelationSum N μ = ∑_{k=1}^{N-1}(N-k) μ^k`。

[English] Auxiliary weighted sum `∑_{k=0}^{N-1}(N-k) μ^k`.
It differs from the exported `weightedCorrelationSum` by `N`:
`weightedCorrelationSum N μ = ∑_{k=1}^{N-1}(N-k) μ^k`. -/
noncomputable def wsum (N : ℕ) (μ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ((N - k : ℕ) : ℝ) * μ ^ k

/-! ### Boundary counting / 边界计数 -/

/-- 【中文】固定左端点 `N` 时，`∑_{i<N} μ^{|i-N|} = ∑_{k<N} μ^{k+1}`。
用 `sum_range_reflect` 把递减指数反转为递增指数。

[English] With the right endpoint `N` fixed,
`∑_{i<N} μ^{|i-N|} = ∑_{k<N} μ^{k+1}`.  `sum_range_reflect` reverses the
decreasing exponents into increasing ones. -/
lemma sum_dist_left (N : ℕ) (μ : ℝ) :
    (∑ i ∈ Finset.range N, μ ^ Nat.dist i N) =
      ∑ k ∈ Finset.range N, μ ^ (k + 1) := by
  have hrefl := Finset.sum_range_reflect (fun k => μ ^ (k + 1)) N
  rw [← hrefl]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have h : N - j = (N - 1 - j) + 1 := by omega
  rw [Nat.dist_eq_sub_of_le hjN.le, h]

/-- 【中文】固定左端点 `N` 时，`∑_{j<N} μ^{|N-j|} = ∑_{k<N} μ^{k+1}`。

[English] With the left endpoint `N` fixed,
`∑_{j<N} μ^{|N-j|} = ∑_{k<N} μ^{k+1}`. -/
lemma sum_dist_right (N : ℕ) (μ : ℝ) :
    (∑ j ∈ Finset.range N, μ ^ Nat.dist N j) =
      ∑ k ∈ Finset.range N, μ ^ (k + 1) := by
  have hrefl := Finset.sum_range_reflect (fun k => μ ^ (k + 1)) N
  rw [← hrefl]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have h : N - j = (N - 1 - j) + 1 := by omega
  rw [Nat.dist_eq_sub_of_le_right hjN.le, h]

/-! ### One-step recurrence / 单步递推 -/

/-- 【中文】取向双重和的单步递推：
`S_{N+1} = S_N + 2∑_{k=1}^{N} μ^k + 1`。
新增的第 `N` 行与第 `N` 列各贡献同一组边界和，对角元贡献 `1`。

[English] One-step recurrence for the orientational double sum:
`S_{N+1} = S_N + 2∑_{k=1}^{N} μ^k + 1`.
The new row and column at index `N` each contribute the same boundary sum,
and the diagonal entry contributes `1`. -/
lemma orientationPairSum_succ (N : ℕ) (μ : ℝ) :
    orientationPairSum (N + 1) μ =
      orientationPairSum N μ + 2 * (∑ k ∈ Finset.range N, μ ^ (k + 1)) + 1 := by
  unfold orientationPairSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp_rw [Finset.sum_range_succ]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_dist_left N μ, sum_dist_right N μ]
  simp [Nat.dist_self]
  ring

/-- 【中文】辅助加权和的单步递推：
`∑_{k<N+1}(N+1-k) μ^k = ∑_{k<N}(N-k) μ^k + ∑_{k<N+1} μ^k`。

[English] One-step recurrence for the auxiliary weighted sum:
`∑_{k<N+1}(N+1-k) μ^k = ∑_{k<N}(N-k) μ^k + ∑_{k<N+1} μ^k`. -/
lemma wsum_succ (N : ℕ) (μ : ℝ) :
    wsum (N + 1) μ = wsum N μ + ∑ k ∈ Finset.range (N + 1), μ ^ k := by
  unfold wsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hL : (∑ k ∈ Finset.range N, ((N + 1 - k : ℕ) : ℝ) * μ ^ k) =
      (∑ k ∈ Finset.range N, ((N - k : ℕ) : ℝ) * μ ^ k) +
        ∑ k ∈ Finset.range N, μ ^ k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hcoef : ((N + 1 - k : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) + 1 := by
      have : N + 1 - k = (N - k) + 1 := by omega
      rw [this]
      norm_num
    rw [hcoef, add_mul, one_mul]
  rw [hL]
  have hb : ((N + 1 - N : ℕ) : ℝ) = 1 := by
    have : N + 1 - N = 1 := by omega
    rw [this]
    norm_num
  rw [hb, one_mul]
  ring

/-! ### The finite-chain sum / 有限链求和 -/

/-- 【中文】`wsum` 与卡片求和的关系：
`∑_{k=0}^{N-1}(N-k) μ^k = N + ∑_{k=1}^{N-1}(N-k) μ^k`。
这里使用 `sum_range_succ'` 分离 `k = 0` 项。

[English] Relation between `wsum` and the card's sum:
`∑_{k=0}^{N-1}(N-k) μ^k = N + ∑_{k=1}^{N-1}(N-k) μ^k`.
`sum_range_succ'` separates the `k = 0` term. -/
lemma wsum_eq_weightedCorrelationSum (N : ℕ) (μ : ℝ) :
    wsum N μ = weightedCorrelationSum N μ + (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [wsum, weightedCorrelationSum]
  · have hNr : N - 1 + 1 = N := Nat.sub_add_cancel hN
    unfold wsum weightedCorrelationSum
    rw [← hNr, Finset.sum_range_succ']
    simp

/-- 【中文】取向双重和与辅助加权和的关系：
`S_N = 2∑_{k=0}^{N-1}(N-k) μ^k - N`。
由递推与几何和 `∑_{k<N+1} μ^k = 1 + ∑_{k<N} μ^{k+1}` 归纳得到。

[English] Relation between the orientational double sum and the auxiliary
weighted sum: `S_N = 2∑_{k=0}^{N-1}(N-k) μ^k - N`.
Proved by induction from the recurrence and the geometric identity
`∑_{k<N+1} μ^k = 1 + ∑_{k<N} μ^{k+1}`. -/
lemma orientationPairSum_eq_wsum (N : ℕ) (μ : ℝ) :
    orientationPairSum N μ = 2 * wsum N μ - (N : ℝ) := by
  induction N with
  | zero => simp [orientationPairSum, wsum]
  | succ N ih =>
      rw [orientationPairSum_succ, ih, wsum_succ]
      have hG : (∑ k ∈ Finset.range N, μ ^ (k + 1)) =
          (∑ k ∈ Finset.range (N + 1), μ ^ k) - 1 := by
        rw [Finset.sum_range_succ' (fun k => μ ^ k) N]
        ring
      rw [hG]
      push_cast
      ring

/-- 【中文】精确有限链求和：
`∑_{i<N}∑_{j<N} μ^{|i-j|} = N + 2∑_{k=1}^{N-1}(N-k) μ^k`。

[English] Exact finite-chain sum:
`∑_{i<N}∑_{j<N} μ^{|i-j|} = N + 2∑_{k=1}^{N-1}(N-k) μ^k`. -/
theorem orientationPairSum_finiteSum (N : ℕ) (μ : ℝ) :
    orientationPairSum N μ =
      (N : ℝ) + 2 * weightedCorrelationSum N μ := by
  rw [orientationPairSum_eq_wsum, wsum_eq_weightedCorrelationSum]
  ring

/-! ### Geometric identities / 几何级数恒等式 -/

/-- 【中文】`(∑_{k=0}^{N-1} μ^{k+1})(1-μ) = μ - μ^{N+1}`。

[English] `(∑_{k=0}^{N-1} μ^{k+1})(1-μ) = μ - μ^{N+1}`. -/
lemma geom_succ_mul (N : ℕ) (μ : ℝ) :
    (∑ k ∈ Finset.range N, μ ^ (k + 1)) * (1 - μ) = μ - μ ^ (N + 1) := by
  calc
    (∑ k ∈ Finset.range N, μ ^ (k + 1)) * (1 - μ)
        = (μ * ∑ k ∈ Finset.range N, μ ^ k) * (1 - μ) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = μ * ((∑ k ∈ Finset.range N, μ ^ k) * (1 - μ)) := by ring
    _ = μ * (1 - μ ^ N) := by rw [geom_sum_mul_neg]
    _ = μ - μ ^ (N + 1) := by rw [pow_succ]; ring

/-- 【中文】辅助加权和满足
`(1-μ)∑_{k<N}(N-k) μ^k = N - ∑_{k<N} μ^{k+1}`。

[English] The auxiliary weighted sum satisfies
`(1-μ)∑_{k<N}(N-k) μ^k = N - ∑_{k<N} μ^{k+1}`. -/
lemma wsum_mul (N : ℕ) (μ : ℝ) :
    (1 - μ) * wsum N μ =
      (N : ℝ) - ∑ k ∈ Finset.range N, μ ^ (k + 1) := by
  induction N with
  | zero => simp [wsum]
  | succ N ih =>
      rw [wsum_succ]
      simp_rw [Finset.sum_range_succ]
      rw [mul_add, ih, mul_add]
      push_cast
      have hgeom := geom_sum_mul_neg (x := μ) (n := N)
      rw [mul_comm (1 - μ) (∑ x ∈ Finset.range N, μ ^ x), hgeom, pow_succ]
      ring

/-- 【中文】辅助加权和的显式公式
`∑_{k<N}(N-k) μ^k = [N(1-μ) - μ(1-μ^N)]/(1-μ)²`（`μ ≠ 1`）。

[English] Explicit formula for the auxiliary weighted sum
`∑_{k<N}(N-k) μ^k = [N(1-μ) - μ(1-μ^N)]/(1-μ)²` (`μ ≠ 1`). -/
lemma wsum_closed (N : ℕ) (μ : ℝ) (hμ : μ ≠ 1) :
    wsum N μ =
      ((N : ℝ) * (1 - μ) - μ * (1 - μ ^ N)) / (1 - μ) ^ 2 := by
  have h1 : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  have hG : (∑ k ∈ Finset.range N, μ ^ (k + 1)) =
      μ * (1 - μ ^ N) / (1 - μ) := by
    rw [eq_div_iff h1]
    calc
      (∑ k ∈ Finset.range N, μ ^ (k + 1)) * (1 - μ) = μ - μ ^ (N + 1) :=
        geom_succ_mul N μ
      _ = μ * (1 - μ ^ N) := by rw [pow_succ]; ring
  have hm := wsum_mul N μ
  rw [hG] at hm
  rw [eq_div_iff (pow_ne_zero 2 h1)]
  field_simp at hm ⊢
  linarith

/-- 【中文】取向双重和的闭式：
`∑_{i<N}∑_{j<N} μ^{|i-j|}
 = N(1+μ)/(1-μ) - 2μ(1-μ^N)/(1-μ)²`（`μ ≠ 1`）。

[English] Closed form of the orientational double sum:
`∑_{i<N}∑_{j<N} μ^{|i-j|}
 = N(1+μ)/(1-μ) - 2μ(1-μ^N)/(1-μ)²` (`μ ≠ 1`). -/
theorem orientationPairSum_closed (N : ℕ) (μ : ℝ) (hμ : μ ≠ 1) :
    orientationPairSum N μ =
      (N : ℝ) * (1 + μ) / (1 - μ) - 2 * μ * (1 - μ ^ N) / (1 - μ) ^ 2 := by
  rw [orientationPairSum_eq_wsum, wsum_closed N μ hμ]
  have h1 : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  field_simp
  ring

/-! ### End-to-end variance / 端到端均方距离 -/

/-- 【中文】`⟨R_N²⟩ = b² · ∑_{i<N}∑_{j<N} μ^{|i-j|}`，
把键长因子从双重和中提出。

[English] `⟨R_N²⟩ = b² · ∑_{i<N}∑_{j<N} μ^{|i-j|}`: factor the bond length
out of the double sum. -/
lemma endToEndVariance_eq_b2_mul (N : ℕ) (b μ : ℝ) :
    endToEndVariance N b μ = b ^ 2 * orientationPairSum N μ := by
  unfold endToEndVariance orientationPairSum bondCorrelation
  simp_rw [Finset.mul_sum]

/-- 【中文】卡片中的精确有限链端到端求和：
`⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`。

[English] The card's exact finite-chain end-to-end sum:
`⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`. -/
theorem endToEndVariance_finiteSum (N : ℕ) (b μ : ℝ) :
    endToEndVariance N b μ =
      (N : ℝ) * b ^ 2 + 2 * b ^ 2 * weightedCorrelationSum N μ := by
  rw [endToEndVariance_eq_b2_mul, orientationPairSum_finiteSum]
  ring

/-- 【中文】有限链端到端均方距离的闭式：
`⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`（`μ ≠ 1`）。

[English] Closed form of the finite-chain mean-square end-to-end distance:
`⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²` (`μ ≠ 1`). -/
theorem endToEndVariance_closedForm (N : ℕ) (b μ : ℝ) (hμ : μ ≠ 1) :
    endToEndVariance N b μ =
      (N : ℝ) * b ^ 2 * (1 + μ) / (1 - μ) -
        2 * b ^ 2 * μ * (1 - μ ^ N) / (1 - μ) ^ 2 := by
  rw [endToEndVariance_eq_b2_mul, orientationPairSum_closed N μ hμ]
  ring

/-! ### Correlation hypothesis interface / 关联假设接口 -/

/-- 【中文】若某个具体关联矩阵满足卡片的自由旋转链假设
`corr i j = b² μ^{|i-j|}`，则其端到端双重求和等于模型 `endToEndVariance`。
这是把“系综平均后的关联值”接入模型定义的显式桥接引理。

[English] If a concrete correlation matrix satisfies the card's freely
rotating chain hypothesis `corr i j = b² μ^{|i-j|}`, then its end-to-end
double sum equals the model `endToEndVariance`.  This is the explicit bridge
from the ensemble-averaged correlation values to the model definition. -/
theorem endToEndVarianceOfCorrelation_frc (N : ℕ) (b μ : ℝ)
    (corr : ℕ → ℕ → ℝ)
    (hcorr : ∀ i j, corr i j = b ^ 2 * μ ^ Nat.dist i j) :
    endToEndVarianceOfCorrelation N corr = endToEndVariance N b μ := by
  unfold endToEndVarianceOfCorrelation endToEndVariance bondCorrelation
  simp_rw [hcorr]

end FRC
