/-
  TH-000134 — Flory–Stockmayer Gelation Criterion (FSGEL)
  Proofs module.

  This module proves the mathematical content of the theory card for the
  tree-like branching model.  The generating function is
  `offspringGF n p s = (1 - p + p s)^n`, where `n = f - 1` is the number of
  outgoing bonds of a visited unit, and the card's extinction probability is
  the least fixed point `extinctionProb n p` of `G` in `[0,1]`.

  Main results proved here:

  * `extinctionProb_fixedPoint`: `q = G q`, the card's generating-function
    equation.
  * `extinctionProb_isLeastFixedPoint`: `q` is the smallest root in `[0,1]`.
  * `fixedPoint_eq_one_of_mean_le_one`: when the mean offspring number
    `n p` is at most one, every fixed point in `[0,1]` equals `1`.
  * `extinctionProb_eq_one_of_mean_le_one`: consequently `q = 1` for
    `p ≤ p_c`.
  * `offspringGF_lt_self_of_supercritical`: when `n p > 1` there is a point
    `1 - t ∈ [0,1)` with `G(1-t) < 1-t`; this shows that the iteration from
    `0` stays below `1`.
  * `extinctionProb_lt_one_of_supercritical`: consequently `q < 1` for
    `p > p_c`, and `survivalProb n p = 1 - q > 0`.

  理论卡 TH-000134 —— Flory–Stockmayer 凝胶化判据（FSGEL），证明模块。

  本模块对树状支化模型证明理论卡的数学内容。生成函数为
  `offspringGF n p s = (1 - p + p s)^n`，其中 `n = f - 1` 是被访问单元的
  出键数，卡片的灭绝概率是 `G` 在 `[0,1]` 中的最小不动点
  `extinctionProb n p`。

  这里证明的主要结果：

  * `extinctionProb_fixedPoint`：`q = G q`，即卡片的生成函数方程。
  * `extinctionProb_isLeastFixedPoint`：`q` 是 `[0,1]` 中的最小根。
  * `fixedPoint_eq_one_of_mean_le_one`：当平均后代数 `n p` 不超过 1 时，
    `[0,1]` 中每个不动点都等于 `1`。
  * `extinctionProb_eq_one_of_mean_le_one`：于是 `p ≤ p_c` 时 `q = 1`。
  * `offspringGF_lt_self_of_supercritical`：当 `n p > 1` 时存在
    `1 - t ∈ [0,1)` 使 `G(1-t) < 1-t`；这说明从 `0` 出发的迭代停留在 `1`
    以下。
  * `extinctionProb_lt_one_of_supercritical`：于是 `p > p_c` 时 `q < 1`，
    且 `survivalProb n p = 1 - q > 0`。
-/
import Definitions

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace FSGEL

lemma offspringGF_continuous (n : ℕ) (p : ℝ) : Continuous (offspringGF n p) := by
  have h : Continuous (fun s : ℝ => 1 - p + p * s) := by
    have h1 : Continuous (fun s : ℝ => (p : ℝ) * s) := continuous_const.mul continuous_id
    exact continuous_const.add h1
  exact (continuous_pow n).comp h

lemma offspringGF_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ offspringGF n p s := by
  apply pow_nonneg
  nlinarith [mul_nonneg hp0 hs0]

lemma offspringGF_le_one (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : offspringGF n p s ≤ 1 := by
  apply pow_le_one₀
  · nlinarith [mul_nonneg hp0 hs0]
  · nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hs1)]

lemma offspringGF_mono (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    offspringGF n p s ≤ offspringGF n p t := by
  apply pow_le_pow_left₀
  · nlinarith [mul_nonneg hp0 hs0]
  · nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hst)]

lemma extinctionIterate_succ (n : ℕ) (p : ℝ) (k : ℕ) :
    extinctionIterate n p (k+1) = offspringGF n p (extinctionIterate n p k) := by
  simp [extinctionIterate, Function.iterate_succ_apply']

lemma extinctionIterate_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ extinctionIterate n p k := by
  induction k with
  | zero => simp [extinctionIterate]
  | succ k ih =>
      rw [extinctionIterate_succ]
      exact offspringGF_nonneg n p hp0 hp1 ih

lemma extinctionIterate_le_one (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    extinctionIterate n p k ≤ 1 := by
  induction k with
  | zero => simp [extinctionIterate]
  | succ k ih =>
      rw [extinctionIterate_succ]
      exact offspringGF_le_one n p hp0 hp1 (extinctionIterate_nonneg n p hp0 hp1 k) ih

lemma extinctionIterate_step (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    extinctionIterate n p k ≤ extinctionIterate n p (k+1) := by
  induction k with
  | zero =>
      rw [extinctionIterate_succ]
      simpa [extinctionIterate] using offspringGF_nonneg n p hp0 hp1 (le_refl (0:ℝ))
  | succ k ih =>
      rw [extinctionIterate_succ, extinctionIterate_succ]
      exact offspringGF_mono n p hp0 hp1 (extinctionIterate_nonneg n p hp0 hp1 k) ih

lemma extinctionIterate_mono (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Monotone (extinctionIterate n p) :=
  monotone_nat_of_le_succ (extinctionIterate_step n p hp0 hp1)

lemma extinctionIterate_bddAbove (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BddAbove (Set.range (extinctionIterate n p)) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact extinctionIterate_le_one n p hp0 hp1 k⟩

lemma extinctionIterate_tendsto (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto (extinctionIterate n p) Filter.atTop (nhds (extinctionProb n p)) := by
  simpa [extinctionProb] using tendsto_atTop_ciSup (extinctionIterate_mono n p hp0 hp1)
    (extinctionIterate_bddAbove n p hp0 hp1)

lemma extinctionProb_fixed (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    offspringGF n p (extinctionProb n p) = extinctionProb n p := by
  have hlim := extinctionIterate_tendsto n p hp0 hp1
  have hshift : Filter.Tendsto (fun k : ℕ => extinctionIterate n p (k+1)) Filter.atTop
      (nhds (extinctionProb n p)) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hcomp : Filter.Tendsto (fun k : ℕ => offspringGF n p (extinctionIterate n p k))
      Filter.atTop (nhds (offspringGF n p (extinctionProb n p))) :=
    (offspringGF_continuous n p).tendsto (extinctionProb n p) |>.comp hlim
  have hcomp' : Filter.Tendsto (fun k : ℕ => extinctionIterate n p (k+1)) Filter.atTop
      (nhds (offspringGF n p (extinctionProb n p))) := by
    convert hcomp using 1
    funext k
    exact extinctionIterate_succ n p k
  exact tendsto_nhds_unique hcomp' hshift

lemma extinctionProb_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ extinctionProb n p := by
  have h : extinctionIterate n p 0 ≤ ⨆ k : ℕ, extinctionIterate n p k :=
    le_ciSup (extinctionIterate_bddAbove n p hp0 hp1) 0
  have h0 : extinctionIterate n p 0 = 0 := rfl
  rw [h0] at h
  simpa [extinctionProb] using h

lemma extinctionProb_le_one (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    extinctionProb n p ≤ 1 :=
  ciSup_le (fun k => extinctionIterate_le_one n p hp0 hp1 k)

lemma extinctionProb_fixedPoint (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FixedPoint n p (extinctionProb n p) :=
  ⟨extinctionProb_nonneg n p hp0 hp1, extinctionProb_le_one n p hp0 hp1,
    extinctionProb_fixed n p hp0 hp1⟩

lemma extinctionProb_least (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ r, FixedPoint n p r → extinctionProb n p ≤ r := by
  intro r hr
  obtain ⟨hr0, hr1, hrfix⟩ := hr
  have hb : ∀ k, extinctionIterate n p k ≤ r := by
    intro k
    induction k with
    | zero => simpa [extinctionIterate] using hr0
    | succ k ih =>
        rw [extinctionIterate_succ]
        calc offspringGF n p (extinctionIterate n p k)
            ≤ offspringGF n p r :=
              offspringGF_mono n p hp0 hp1 (extinctionIterate_nonneg n p hp0 hp1 k) ih
          _ = r := hrfix
  exact ciSup_le hb

lemma extinctionProb_isLeastFixedPoint (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLeastFixedPoint n p (extinctionProb n p) :=
  ⟨extinctionProb_fixedPoint n p hp0 hp1, extinctionProb_least n p hp0 hp1⟩

/-! ### Strict Bernoulli inequality

The subcritical argument needs the strict form of Bernoulli's inequality for
integer exponents at least two.  The proof is an elementary induction. -/

lemma one_sub_mul_lt_pow_add_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    1 - ((k + 2 : ℕ) : ℝ) * x < (1 - x) ^ (k + 2) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  induction k with
  | zero =>
      have h : (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 := by ring
      rw [h]
      norm_num
      nlinarith [pow_pos hx0 2]
  | succ k ih =>
      have hstep : (1 - x) * (1 - ((k + 2 : ℕ) : ℝ) * x)
          < (1 - x) * (1 - x) ^ (k + 2) :=
        mul_lt_mul_of_pos_left ih hpos
      have hexp : (1 - x) * (1 - ((k + 2 : ℕ) : ℝ) * x)
          = 1 - ((k + 3 : ℕ) : ℝ) * x + ((k + 2 : ℕ) : ℝ) * x ^ 2 := by
        push_cast
        ring
      have hpow : (1 - x) * (1 - x) ^ (k + 2) = (1 - x) ^ (k + 3) := by
        rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
        ring
      have hge : 1 - ((k + 3 : ℕ) : ℝ) * x
          ≤ 1 - ((k + 3 : ℕ) : ℝ) * x + ((k + 2 : ℕ) : ℝ) * x ^ 2 := by
        have : 0 ≤ ((k + 2 : ℕ) : ℝ) * x ^ 2 := by positivity
        linarith
      calc 1 - ((k + 3 : ℕ) : ℝ) * x
          ≤ 1 - ((k + 3 : ℕ) : ℝ) * x + ((k + 2 : ℕ) : ℝ) * x ^ 2 := hge
        _ = (1 - x) * (1 - ((k + 2 : ℕ) : ℝ) * x) := hexp.symm
        _ < (1 - x) * (1 - x) ^ (k + 2) := hstep
        _ = (1 - x) ^ (k + 3) := hpow

/-- Strict Bernoulli inequality `1 - n x < (1 - x)^n` for `n ≥ 2` and
`0 < x < 1`.

  当 `n ≥ 2`、`0 < x < 1` 时的严格 Bernoulli 不等式
`1 - n x < (1 - x)^n`。 -/
lemma one_sub_mul_lt_pow_of_two_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn : 2 ≤ n) : 1 - (n : ℝ) * x < (1 - x) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact one_sub_mul_lt_pow_add_two hx0 hx1 k

/-! ### Subcritical and critical regime: `q = 1` -/

/-- **Subcritical/critical fixed point is `1`.**  If the mean offspring number
`n p` is at most `1`, then every fixed point of `G` in `[0,1]` equals `1`.
Together with `extinctionProb_isLeastFixedPoint` this gives `q = 1` for
`p ≤ p_c`.

  **次临界/临界不动点等于 1。** 若平均后代数 `n p` 不超过 `1`，则 `G` 在
`[0,1]` 中的每个不动点都等于 `1`。结合
`extinctionProb_isLeastFixedPoint` 便得到 `p ≤ p_c` 时 `q = 1`。 -/
lemma fixedPoint_eq_one_of_mean_le_one (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : (n : ℝ) * p ≤ 1)
    {q : ℝ} (hq : FixedPoint n p q) : q = 1 := by
  obtain ⟨hq0, hq1, hqfix⟩ := hq
  have hs0 : 0 ≤ 1 - q := by linarith
  have hs1 : 1 - q ≤ 1 := by linarith
  have hfix' : (1 - p * (1 - q)) ^ n = 1 - (1 - q) := by
    have h1 : (1 - p + p * q) ^ n = q := by simpa [offspringGF] using hqfix
    have hbase : 1 - p + p * q = 1 - p * (1 - q) := by ring
    rw [hbase] at h1
    rw [h1]
    ring
  have hbern : 1 - (n : ℝ) * (p * (1 - q)) ≤ (1 - p * (1 - q)) ^ n := by
    have hcond : -1 ≤ 1 - p * (1 - q) := by nlinarith
    have h := one_add_mul_sub_le_pow (a := 1 - p * (1 - q)) hcond n
    convert h using 2 <;> ring
  rw [hfix'] at hbern
  have hprod_le : (1 - q) * (1 - (n : ℝ) * p) ≤ 0 := by nlinarith
  have hprod_nonneg : 0 ≤ (1 - q) * (1 - (n : ℝ) * p) :=
    mul_nonneg hs0 (by linarith)
  have hprod : (1 - q) * (1 - (n : ℝ) * p) = 0 := le_antisymm hprod_le hprod_nonneg
  rcases mul_eq_zero.mp hprod with hs | hnp
  · linarith
  · by_cases hzero : 1 - q = 0
    · linarith
    · have hs_pos : 0 < 1 - q := lt_of_le_of_ne hs0 (Ne.symm hzero)
      have hnp1 : (n : ℝ) * p = 1 := by linarith
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hp_pos : 0 < p := by nlinarith
      have hp_lt_one : p < 1 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        nlinarith
      have hx0 : 0 < p * (1 - q) := mul_pos hp_pos hs_pos
      have hx1 : p * (1 - q) < 1 := by
        have hle : p * (1 - q) ≤ p * 1 :=
          mul_le_mul_of_nonneg_left hs1 hp0
        linarith
      have hstrict := one_sub_mul_lt_pow_of_two_le hx0 hx1 hn
      rw [hfix'] at hstrict
      have hnpq : (n : ℝ) * (p * (1 - q)) = 1 - q := by nlinarith
      linarith

/-- **Subcritical/critical extinction probability.**  For `p ≤ p_c`, i.e.
`n p ≤ 1`, the least fixed point is `1`.

  **次临界/临界灭绝概率。** 当 `p ≤ p_c`（即 `n p ≤ 1`）时，最小不动点为 `1`。 -/
lemma extinctionProb_eq_one_of_mean_le_one (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : (n : ℝ) * p ≤ 1) :
    extinctionProb n p = 1 :=
  fixedPoint_eq_one_of_mean_le_one n hn p hp0 hp1 hmean
    (extinctionProb_fixedPoint n p hp0 hp1)

/-! ### Supercritical regime: a value below `1` where `G(s) < s` -/

/-- **Existence of a descending point in the supercritical regime.**  If the
mean offspring number satisfies `1 < n p`, then there is `t ∈ (0,1]` such that
`G(1 - t) < 1 - t`.  The proof uses the elementary lower bound
`n x (1-x)^(n-1) ≤ 1 - (1-x)^n` for the geometric sum together with
Bernoulli's inequality, and the explicit choice
`t = n (n p - 1) / (2 (n p)^2 (n - 1))`.

  **超临界情形下存在下降点。** 若平均后代数满足 `1 < n p`，则存在
`t ∈ (0,1]` 使 `G(1 - t) < 1 - t`。证明使用几何和的下界
`n x (1-x)^(n-1) ≤ 1 - (1-x)^n` 与 Bernoulli 不等式，并显式取
`t = n (n p - 1) / (2 (n p)^2 (n - 1))`。 -/
lemma offspringGF_lt_self_of_supercritical (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : 1 < (n : ℝ) * p) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ offspringGF n p (1 - t) < 1 - t := by
  set m : ℝ := (n : ℝ) * p with hm
  have hm_gt_one : 1 < m := hmean
  have hm_pos : 0 < m := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp_pos : 0 < p := by nlinarith
  have hp_eq : p = m / (n : ℝ) := by
    rw [hm]
    field_simp
  set t : ℝ := (n : ℝ) * (m - 1) / (2 * m ^ 2 * ((n : ℝ) - 1)) with ht
  have ht_pos : 0 < t := by
    rw [ht]
    apply div_pos
    · nlinarith
    · positivity
  have ht_lt_one : t < 1 := by
    rw [ht, div_lt_one (by positivity)]
    have h1 : (n : ℝ) * (m - 1) < (n : ℝ) * m :=
      mul_lt_mul_of_pos_left (by linarith) hnR
    have h2 : (n : ℝ) * m ≤ 2 * m * ((n : ℝ) - 1) := by nlinarith
    have h3 : 2 * m * ((n : ℝ) - 1) ≤ 2 * m ^ 2 * ((n : ℝ) - 1) := by
      have hm_le : m ≤ m ^ 2 := by nlinarith [mul_pos hm_pos (by linarith : 0 < m - 1)]
      have hfac : 0 ≤ 2 * ((n : ℝ) - 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hm_le hfac]
    linarith
  have hx0 : 0 < p * t := mul_pos hp_pos ht_pos
  have hx1 : p * t < 1 := by
    have hle : p * t ≤ 1 * t := mul_le_mul_of_nonneg_right hp1 (le_of_lt ht_pos)
    linarith
  have hbase : 1 - p + p * (1 - t) = 1 - p * t := by ring
  have hsum : (n : ℝ) * (1 - p * t) ^ (n - 1)
      ≤ ∑ i ∈ Finset.range n, (1 - p * t) ^ i := by
    calc (n : ℝ) * (1 - p * t) ^ (n - 1)
        = ∑ _i ∈ Finset.range n, (1 - p * t) ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, (1 - p * t) ^ i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hgeom : (p * t) * (∑ i ∈ Finset.range n, (1 - p * t) ^ i)
      = 1 - (1 - p * t) ^ n := by
    have h := geom_sum_mul_neg (1 - p * t) n
    rw [show 1 - (1 - p * t) = p * t by ring] at h
    rwa [mul_comm] at h
  have hlow1 : (n : ℝ) * (p * t) * (1 - p * t) ^ (n - 1)
      ≤ 1 - (1 - p * t) ^ n := by
    calc (n : ℝ) * (p * t) * (1 - p * t) ^ (n - 1)
        = (p * t) * ((n : ℝ) * (1 - p * t) ^ (n - 1)) := by ring
      _ ≤ (p * t) * (∑ i ∈ Finset.range n, (1 - p * t) ^ i) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt hx0)
      _ = 1 - (1 - p * t) ^ n := hgeom
  have hbern : 1 - ((n : ℝ) - 1) * (p * t) ≤ (1 - p * t) ^ (n - 1) := by
    have hcond : -1 ≤ 1 - p * t := by linarith
    have h := one_add_mul_sub_le_pow (a := 1 - p * t) hcond (n - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    convert h using 2 <;> ring
  have hlow2 : (n : ℝ) * (p * t) * (1 - ((n : ℝ) - 1) * (p * t))
      ≤ (n : ℝ) * (p * t) * (1 - p * t) ^ (n - 1) := by
    apply mul_le_mul_of_nonneg_left hbern
    positivity
  have hlow : (n : ℝ) * (p * t) * (1 - ((n : ℝ) - 1) * (p * t))
      ≤ 1 - (1 - p * t) ^ n := le_trans hlow2 hlow1
  have hkey : t - (n : ℝ) * (p * t) * (1 - ((n : ℝ) - 1) * (p * t))
      = - ((n : ℝ) * (m - 1) ^ 2 / (4 * m ^ 2 * ((n : ℝ) - 1))) := by
    rw [ht, hp_eq]
    field_simp
    ring
  have hneg : (0 : ℝ) < (n : ℝ) * (m - 1) ^ 2 / (4 * m ^ 2 * ((n : ℝ) - 1)) := by
    positivity
  refine ⟨t, ht_pos, le_of_lt ht_lt_one, ?_⟩
  rw [offspringGF, hbase]
  have hdiff : (1 - p * t) ^ n - (1 - t)
      ≤ - ((n : ℝ) * (m - 1) ^ 2 / (4 * m ^ 2 * ((n : ℝ) - 1))) := by
    have hfirst : (1 - p * t) ^ n - (1 - t)
        ≤ t - (n : ℝ) * (p * t) * (1 - ((n : ℝ) - 1) * (p * t)) := by linarith
    linarith
  linarith

/-- **Supercritical extinction probability is below one.**  If `1 < n p` then
the least fixed point of `G` in `[0,1]` satisfies `q < 1`; consequently the
survival probability `1 - q` is positive.

  **超临界灭绝概率小于 1。** 若 `1 < n p`，则 `G` 在 `[0,1]` 中的最小不动点
满足 `q < 1`；于是存活概率 `1 - q` 为正。 -/
lemma extinctionProb_lt_one_of_supercritical (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : 1 < (n : ℝ) * p) :
    extinctionProb n p < 1 := by
  obtain ⟨t, ht0, ht1, hlt⟩ := offspringGF_lt_self_of_supercritical n hn p hp0 hp1 hmean
  have hb : ∀ k, extinctionIterate n p k ≤ 1 - t := by
    intro k
    induction k with
    | zero => simpa [extinctionIterate] using (by linarith : (0 : ℝ) ≤ 1 - t)
    | succ k ih =>
        rw [extinctionIterate_succ]
        calc offspringGF n p (extinctionIterate n p k)
            ≤ offspringGF n p (1 - t) :=
              offspringGF_mono n p hp0 hp1 (extinctionIterate_nonneg n p hp0 hp1 k) ih
          _ ≤ 1 - t := le_of_lt hlt
  have hle : extinctionProb n p ≤ 1 - t := ciSup_le hb
  linarith

/-- **Subcritical/critical survival probability vanishes.**  For `n p ≤ 1`,
i.e. `p ≤ p_c`, the survival probability `1 - q` is zero.

  **次临界/临界存活概率为零。** 当 `n p ≤ 1`（即 `p ≤ p_c`）时，存活概率
`1 - q` 为零。 -/
lemma survivalProb_eq_zero_of_mean_le_one (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : (n : ℝ) * p ≤ 1) :
    survivalProb n p = 0 := by
  rw [survivalProb, extinctionProb_eq_one_of_mean_le_one n hn p hp0 hp1 hmean]
  norm_num

/-- **Supercritical survival probability is positive.**  For `1 < n p`, i.e.
`p_c < p`, the survival probability `1 - q` is positive.

  **超临界存活概率为正。** 当 `1 < n p`（即 `p_c < p`）时，存活概率 `1 - q`
为正。 -/
lemma survivalProb_pos_of_supercritical (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : 1 < (n : ℝ) * p) :
    0 < survivalProb n p := by
  rw [survivalProb]
  linarith [extinctionProb_lt_one_of_supercritical n hn p hp0 hp1 hmean]

/-! ### Functionality `f` versus number of outgoing bonds `f - 1` -/

/-- The critical conversion of an `f`-functional monomer is
`1/(f - 1)`, the reciprocal of its number of outgoing bonds.

  官能度为 `f` 的单体的临界转化率为 `1/(f - 1)`，即其出键数的倒数。 -/
lemma criticalConversion_outgoingBonds (f : ℕ) (hf : 1 ≤ f) :
    criticalConversion (outgoingBonds f) = 1 / ((f : ℝ) - 1) := by
  simp [criticalConversion, outgoingBonds, Nat.cast_sub hf]

/-- The mean number of new bonds per visited unit is `(f - 1) p`.

  每个被访问单元新增键的平均数为 `(f - 1) p`。 -/
lemma meanOffspring_outgoingBonds (f : ℕ) (hf : 1 ≤ f) (p : ℝ) :
    meanOffspring (outgoingBonds f) p = ((f : ℝ) - 1) * p := by
  simp [meanOffspring, outgoingBonds, Nat.cast_sub hf]

/-- The card's threshold `p ≤ p_c` is equivalent to `(f - 1) p ≤ 1`.

  卡片的阈值条件 `p ≤ p_c` 等价于 `(f - 1) p ≤ 1`。 -/
lemma criticalConversion_threshold (f : ℕ) (hf : 2 ≤ f) (p : ℝ) :
    p ≤ criticalConversion (outgoingBonds f) ↔ ((f : ℝ) - 1) * p ≤ 1 := by
  rw [criticalConversion_outgoingBonds f (by omega)]
  have hpos : (0 : ℝ) < (f : ℝ) - 1 := by
    have : (1 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 1 < f)
    linarith
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- The generic threshold form: for `1 ≤ n`,
`p ≤ 1/n ↔ n p ≤ 1`.

  一般阈值形式：当 `1 ≤ n` 时，`p ≤ 1/n ↔ n p ≤ 1`。 -/
lemma le_criticalConversion_iff (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    p ≤ criticalConversion n ↔ (n : ℝ) * p ≤ 1 := by
  rw [criticalConversion]
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

end FSGEL
