/-
  TH-000134 — Flory–Stockmayer Gelation Criterion (FSGEL)
  Statements module: the card-level results and their concrete instances.

  The theory card states, for `f`-functional step-growth monomers with
  `f ≥ 3` and independent bond formation with equal reactivity (probability
  `p`, no intramolecular cyclisation):

  * the mean offspring number is `(f - 1) p` and `p_c = 1/(f - 1)`;
  * the extinction probability `q` of a branch reached through an existing
    bond satisfies `q = (1 - p + p q)^(f-1)` and is the smallest root in
    `[0,1]`;
  * for `p ≤ p_c` one has `q = 1` and almost surely no infinite tree-like
    cluster;
  * for `p > p_c` the smallest root satisfies `0 ≤ q < 1` and an infinite
    cluster has positive probability.

  In the artifact `q` is `extinctionProb (outgoingBonds f) p`, the least fixed
  point of `offspringGF (outgoingBonds f) p` in `[0,1]`, and the probability of
  the complementary event is `survivalProb (outgoingBonds f) p = 1 - q`.  The
  module states the generating-function equation, the least-root property, the
  subcritical and supercritical regimes, and concrete three-functional
  instances (`f = 3`, `p_c = 1/2`).

  理论卡 TH-000134 —— Flory–Stockmayer 凝胶化判据（FSGEL），陈述模块：
卡片级结果及其具体实例。

  理论卡对官能度 `f ≥ 3` 的逐步聚合单体陈述（各键以相同反应活性独立形成，
形成概率为 `p`，无分子内环化）：

  * 平均后代数为 `(f - 1) p`，临界转化率 `p_c = 1/(f - 1)`；
  * 经已有键到达的支化分支的灭绝概率 `q` 满足
    `q = (1 - p + p q)^(f-1)`，并且是 `[0,1]` 中的最小根；
  * 当 `p ≤ p_c` 时 `q = 1`，几乎必然不存在无限树状簇；
  * 当 `p > p_c` 时，最小根满足 `0 ≤ q < 1`，无限簇具有正出现概率。

  在工件中 `q` 就是 `extinctionProb (outgoingBonds f) p`，即
`offspringGF (outgoingBonds f) p` 在 `[0,1]` 中的最小不动点；互补事件的概率
为 `survivalProb (outgoingBonds f) p = 1 - q`。本模块陈述生成函数方程、最小根
性质、次临界与超临界两相，以及具体的三官能度实例（`f = 3`、`p_c = 1/2`）。
-/
import Proofs

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace FSGEL

/-- **Generating-function equation (card level).**  For `f ≥ 3`, `0 ≤ p ≤ 1`
and `n = f - 1`, the extinction probability satisfies
`q = (1 - p + p q)^n`.

  **生成函数方程（卡片级）。** 当 `f ≥ 3`、`0 ≤ p ≤ 1` 且 `n = f - 1` 时，
灭绝概率满足 `q = (1 - p + p q)^n`。 -/
theorem flory_stockmayer_generating_function_equation (f : ℕ) (hf : 3 ≤ f) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    extinctionProb (outgoingBonds f) p
      = offspringGF (outgoingBonds f) p (extinctionProb (outgoingBonds f) p) :=
  (extinctionProb_fixed (outgoingBonds f) p hp0 hp1).symm

/-- **Least-root selection rule (card level).**  For `f ≥ 3` and
`0 ≤ p ≤ 1`, the extinction probability `q` is the smallest root of
`q = (1 - p + p q)^n` in `[0,1]`: it is a fixed point in `[0,1]` and no fixed
point in `[0,1]` lies below it.

  **最小根选取规则（卡片级）。** 当 `f ≥ 3`、`0 ≤ p ≤ 1` 时，灭绝概率 `q`
是 `q = (1 - p + p q)^n` 在 `[0,1]` 中的最小根：它是 `[0,1]` 中的不动点，且
`[0,1]` 中不存在更小的不动点。 -/
theorem flory_stockmayer_least_root (f : ℕ) (hf : 3 ≤ f) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLeastFixedPoint (outgoingBonds f) p (extinctionProb (outgoingBonds f) p) :=
  extinctionProb_isLeastFixedPoint (outgoingBonds f) p hp0 hp1

/-- **Critical conversion (card level).**  The critical conversion is
`p_c = 1/(f - 1)`, and `p ≤ p_c` is equivalent to `(f - 1) p ≤ 1`, i.e. to a
mean offspring number at most one.

  **临界转化率（卡片级）。** 临界转化率为 `p_c = 1/(f - 1)`，且 `p ≤ p_c`
等价于 `(f - 1) p ≤ 1`，即平均后代数不超过 1。 -/
theorem flory_stockmayer_critical_conversion (f : ℕ) (hf : 3 ≤ f) :
    criticalConversion (outgoingBonds f) = 1 / ((f : ℝ) - 1) ∧
    (∀ p : ℝ, p ≤ criticalConversion (outgoingBonds f) ↔
      meanOffspring (outgoingBonds f) p ≤ 1) := by
  refine ⟨criticalConversion_outgoingBonds f (by omega), ?_⟩
  intro p
  rw [meanOffspring_outgoingBonds f (by omega)]
  exact criticalConversion_threshold f (by omega) p

/-- **Subcritical and critical regime (card level).**  For `p ≤ p_c` the
extinction probability is `1`, so the survival probability of an infinite
tree-like cluster is `0` (almost sure extinction).

  **次临界与临界区（卡片级）。** 当 `p ≤ p_c` 时灭绝概率为 `1`，因此无限
树状簇的存活概率为 `0`（几乎必然灭绝）。 -/
theorem flory_stockmayer_subcritical (f : ℕ) (hf : 3 ≤ f) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : p ≤ criticalConversion (outgoingBonds f)) :
    extinctionProb (outgoingBonds f) p = 1 ∧ survivalProb (outgoingBonds f) p = 0 := by
  have hn : 2 ≤ outgoingBonds f := by unfold outgoingBonds; omega
  have hmean_f : ((f : ℝ) - 1) * p ≤ 1 :=
    (criticalConversion_threshold f (by omega) p).mp hpc
  have hmean : (outgoingBonds f : ℝ) * p ≤ 1 := by
    rw [← meanOffspring_outgoingBonds f (by omega)] at hmean_f
    simpa only [meanOffspring] using hmean_f
  exact ⟨extinctionProb_eq_one_of_mean_le_one (outgoingBonds f) hn p hp0 hp1 hmean,
    survivalProb_eq_zero_of_mean_le_one (outgoingBonds f) hn p hp0 hp1 hmean⟩

/-- **Supercritical regime (card level).**  For `p > p_c` the smallest root
satisfies `0 ≤ q < 1`, so the survival probability of an infinite tree-like
cluster is positive.

  **超临界区（卡片级）。** 当 `p > p_c` 时，最小根满足 `0 ≤ q < 1`，因此
无限树状簇的存活概率为正。 -/
theorem flory_stockmayer_supercritical (f : ℕ) (hf : 3 ≤ f) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : criticalConversion (outgoingBonds f) < p) :
    0 ≤ extinctionProb (outgoingBonds f) p ∧
    extinctionProb (outgoingBonds f) p < 1 ∧
    0 < survivalProb (outgoingBonds f) p := by
  have hn : 2 ≤ outgoingBonds f := by unfold outgoingBonds; omega
  have hmean : 1 < (outgoingBonds f : ℝ) * p := by
    have hiff := criticalConversion_threshold f (by omega) p
    by_contra hnot
    have hle : meanOffspring (outgoingBonds f) p ≤ 1 := by
      have hle' : (outgoingBonds f : ℝ) * p ≤ 1 := by linarith
      simpa only [meanOffspring] using hle'
    have hle'' : ((f : ℝ) - 1) * p ≤ 1 := by
      rw [← meanOffspring_outgoingBonds f (by omega)]
      exact hle
    exact absurd (hiff.mpr hle'') (not_le.mpr hpc)
  exact ⟨extinctionProb_nonneg (outgoingBonds f) p hp0 hp1,
    extinctionProb_lt_one_of_supercritical (outgoingBonds f) hn p hp0 hp1 hmean,
    survivalProb_pos_of_supercritical (outgoingBonds f) hn p hp0 hp1 hmean⟩

/-- **Flory–Stockmayer gelation criterion (card capstone).**  For
`f`-functional step-growth monomers with `f ≥ 3`, independent equal-reactivity
bond formation with probability `p ∈ [0,1]` and no intramolecular cyclisation,
let `q` be the least fixed point in `[0,1]` of
`G(s) = (1 - p + p s)^(f-1)`.  Then:

  1. `q = G(q)`, i.e. `q = (1 - p + p q)^(f-1)`, and `q` is the smallest root
     in `[0,1]` (the card's generating-function equation and least-root rule);
  2. the critical conversion is `p_c = 1/(f-1)`, and `p ≤ p_c ↔ (f-1) p ≤ 1`;
  3. for `p ≤ p_c` one has `q = 1` and survival probability `0` (almost surely
     no infinite tree-like cluster);
  4. for `p > p_c` one has `0 ≤ q < 1` and positive survival probability
     (an infinite cluster has positive probability).

  **Flory–Stockmayer 凝胶化判据（卡片总定理）。** 对官能度 `f ≥ 3` 的逐步
聚合单体，设每条潜在键以相同反应活性独立形成、概率 `p ∈ [0,1]`，且无分子内
环化；令 `q` 为 `G(s) = (1 - p + p s)^(f-1)` 在 `[0,1]` 中的最小不动点。则：

  1. `q = G(q)`，即 `q = (1 - p + p q)^(f-1)`，且 `q` 是 `[0,1]` 中的最小根
     （卡片的生成函数方程与最小根规则）；
  2. 临界转化率 `p_c = 1/(f-1)`，且 `p ≤ p_c ↔ (f-1) p ≤ 1`；
  3. 当 `p ≤ p_c` 时 `q = 1` 且存活概率为 `0`（几乎必然不存在无限树状簇）；
  4. 当 `p > p_c` 时 `0 ≤ q < 1` 且存活概率为正（无限簇具有正出现概率）。 -/
theorem flory_stockmayer_criterion (f : ℕ) (hf : 3 ≤ f) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLeastFixedPoint (outgoingBonds f) p (extinctionProb (outgoingBonds f) p) ∧
    extinctionProb (outgoingBonds f) p
      = offspringGF (outgoingBonds f) p (extinctionProb (outgoingBonds f) p) ∧
    (p ≤ criticalConversion (outgoingBonds f) →
      extinctionProb (outgoingBonds f) p = 1 ∧ survivalProb (outgoingBonds f) p = 0) ∧
    (criticalConversion (outgoingBonds f) < p →
      0 ≤ extinctionProb (outgoingBonds f) p ∧
      extinctionProb (outgoingBonds f) p < 1 ∧
      0 < survivalProb (outgoingBonds f) p) ∧
    (p ≤ criticalConversion (outgoingBonds f) ↔ meanOffspring (outgoingBonds f) p ≤ 1) := by
  refine ⟨flory_stockmayer_least_root f hf p hp0 hp1,
    flory_stockmayer_generating_function_equation f hf p hp0 hp1,
    flory_stockmayer_subcritical f hf p hp0 hp1,
    flory_stockmayer_supercritical f hf p hp0 hp1, ?_⟩
  rw [meanOffspring_outgoingBonds f (by omega)]
  exact criticalConversion_threshold f (by omega) p

/-! ### Concrete three-functional instances (`f = 3`, `p_c = 1/2`)

For `f = 3` there are `n = 2` outgoing bonds, so `G(s) = (1 - p + p s)^2` and
`p_c = 1/2`.  At `p = 9/10` the fixed-point equation
`q = (1/10 + 9 q/10)^2` has the roots `1/81` and `1`; since the least root is
below one, the extinction probability is exactly `1/81` and the survival
probability is `80/81`.

  三官能度具体实例（`f = 3`，`p_c = 1/2`）

当 `f = 3` 时出键数 `n = 2`，故 `G(s) = (1 - p + p s)^2`、`p_c = 1/2`。
在 `p = 9/10` 时，不动点方程 `q = (1/10 + 9 q/10)^2` 的根为 `1/81` 与 `1`；
由于最小根小于 1，灭绝概率恰为 `1/81`，存活概率为 `80/81`。 -/

/-- The critical conversion for three-functional monomers is `1/2`.

  三官能度单体的临界转化率为 `1/2`。 -/
lemma threeFunctional_criticalConversion :
    criticalConversion (outgoingBonds 3) = 1 / 2 := by
  rw [criticalConversion_outgoingBonds 3 (by norm_num)]
  norm_num

/-- Below the threshold (`p = 2/5 < p_c = 1/2`) the extinction probability is
`1` and the survival probability is `0`.

  在阈值以下（`p = 2/5 < p_c = 1/2`）灭绝概率为 `1`，存活概率为 `0`。 -/
lemma threeFunctional_subcritical :
    extinctionProb (outgoingBonds 3) (2 / 5) = 1 ∧
    survivalProb (outgoingBonds 3) (2 / 5) = 0 := by
  have hn : 2 ≤ outgoingBonds 3 := by norm_num [outgoingBonds]
  have hmean : (outgoingBonds 3 : ℝ) * (2 / 5) ≤ 1 := by norm_num [outgoingBonds]
  exact ⟨extinctionProb_eq_one_of_mean_le_one (outgoingBonds 3) hn (2 / 5)
      (by norm_num) (by norm_num) hmean,
    survivalProb_eq_zero_of_mean_le_one (outgoingBonds 3) hn (2 / 5)
      (by norm_num) (by norm_num) hmean⟩

/-- At the threshold (`p = 1/2 = p_c`) the extinction probability is still `1`.

  在阈值处（`p = 1/2 = p_c`）灭绝概率仍为 `1`。 -/
lemma threeFunctional_critical :
    extinctionProb (outgoingBonds 3) (1 / 2) = 1 := by
  have hn : 2 ≤ outgoingBonds 3 := by norm_num [outgoingBonds]
  have hmean : (outgoingBonds 3 : ℝ) * (1 / 2) ≤ 1 := by norm_num [outgoingBonds]
  exact extinctionProb_eq_one_of_mean_le_one (outgoingBonds 3) hn (1 / 2)
    (by norm_num) (by norm_num) hmean

/-- `1/81` is an explicit fixed point of the three-functional generating
function at `p = 9/10`: `(1/10 + 9/10 · 1/81)^2 = 1/81`.

  `1/81` 是三官能度生成函数在 `p = 9/10` 时的显式不动点：
`(1/10 + 9/10 · 1/81)^2 = 1/81`。 -/
lemma threeFunctional_supercritical_fixedPoint :
    offspringGF (outgoingBonds 3) (9 / 10) (1 / 81) = 1 / 81 := by
  norm_num [offspringGF, outgoingBonds]

/-- **Exact supercritical extinction probability.**  For `f = 3` and
`p = 9/10` the extinction probability is exactly `1/81` (the least root, not
the root `1`), so the survival probability is `80/81`.

  **超临界灭绝概率的精确值。** 当 `f = 3`、`p = 9/10` 时，灭绝概率恰为
`1/81`（取最小根而不是根 `1`），故存活概率为 `80/81`。 -/
theorem threeFunctional_supercritical_extinction :
    extinctionProb (outgoingBonds 3) (9 / 10) = 1 / 81 := by
  have hn : 2 ≤ outgoingBonds 3 := by norm_num [outgoingBonds]
  have hlt : extinctionProb (outgoingBonds 3) (9 / 10) < 1 :=
    extinctionProb_lt_one_of_supercritical (outgoingBonds 3) hn (9 / 10)
      (by norm_num) (by norm_num) (by norm_num [outgoingBonds])
  have hfix := extinctionProb_fixedPoint (outgoingBonds 3) (9 / 10)
    (by norm_num) (by norm_num)
  obtain ⟨-, -, hqeq⟩ := hfix
  have hfac : (81 * extinctionProb (outgoingBonds 3) (9 / 10) - 1) *
      (extinctionProb (outgoingBonds 3) (9 / 10) - 1) = 0 := by
    have h0 : offspringGF (outgoingBonds 3) (9 / 10)
        (extinctionProb (outgoingBonds 3) (9 / 10))
          - extinctionProb (outgoingBonds 3) (9 / 10) = 0 := by linarith
    have hfac' : offspringGF (outgoingBonds 3) (9 / 10)
        (extinctionProb (outgoingBonds 3) (9 / 10))
          - extinctionProb (outgoingBonds 3) (9 / 10)
        = (81 * extinctionProb (outgoingBonds 3) (9 / 10) - 1) *
            (extinctionProb (outgoingBonds 3) (9 / 10) - 1) / 100 := by
      norm_num [offspringGF, outgoingBonds]
      ring
    rw [hfac'] at h0
    nlinarith
  rcases mul_eq_zero.mp hfac with hroot | hone
  · linarith
  · linarith

/-- The corresponding supercritical survival probability is `80/81`.

  相应的超临界存活概率为 `80/81`。 -/
lemma threeFunctional_supercritical_survival :
    survivalProb (outgoingBonds 3) (9 / 10) = 80 / 81 := by
  rw [survivalProb, threeFunctional_supercritical_extinction]
  norm_num

end FSGEL
