import Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Carothers

open ChemLean.Kernel Filter

noncomputable section

/-! ## kernel 桥：反应进度与剩余官能团
Bridge to the kernel: extent of reaction and remaining functional groups. -/

/-- 直接复用 kernel 的 `ReactionStoichiometry.amountAt`：不足官能团在进度 `ξ` 后剩余 `2N_A-ξ`。
Direct reuse of the kernel operation `ReactionStoichiometry.amountAt`: the deficient groups left
after extent `ξ` are `2N_A-ξ`. -/
theorem groupsLeft_deficient (NA NB ξ : ℝ) :
    groupsLeft NA NB ξ GroupKind.deficient = 2 * NA - ξ := by
  simp [groupsLeft, condensationStoichiometry, ReactionStoichiometry.amountAt, initialGroups]
  ring

/-- 过量官能团在进度 `ξ` 后剩余 `2N_B-ξ`。
The excess groups left after extent `ξ` are `2N_B-ξ`. -/
theorem groupsLeft_excess (NA NB ξ : ℝ) :
    groupsLeft NA NB ξ GroupKind.excess = 2 * NB - ξ := by
  simp [groupsLeft, condensationStoichiometry, ReactionStoichiometry.amountAt, initialGroups]
  ring

/-- 由转化率给出的进度在代回转化率定义后回到 `p`，即 $p=\xi/(2N_A)$ 与 $\xi=2N_Ap$ 互逆。
The extent built from a conversion returns that conversion, i.e. $p=\xi/(2N_A)$ and
$\xi=2N_Ap$ are mutually inverse. -/
theorem conversionOfExtent_extent {NA p : ℝ} (hNA : NA ≠ 0) :
    conversionOfExtent NA (extentOfConversion NA p) = p := by
  unfold conversionOfExtent extentOfConversion
  have h : 2 * NA ≠ 0 := by
    intro hzero
    exact hNA (by linarith)
  field_simp

/-! ## Carothers 方程的分母与计数推导
Denominator of the Carothers equation and the counting derivation. -/

/-- 分母正性：$0<r\le1$、$0\le p<1$ 时 $1+r-2rp=(1-p)(1+r)+p(1-r)>0$。
Positivity of the denominator: for $0<r\le1$ and $0\le p<1$,
$1+r-2rp=(1-p)(1+r)+p(1-r)>0$. -/
theorem carothers_denom_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 < 1 + r - 2 * r * p := by
  have h1 : 0 < (1 - p) * (1 + r) := by
    have h1a : (0 : ℝ) < 1 - p := by linarith
    have h1b : (0 : ℝ) < 1 + r := by linarith
    exact mul_pos h1a h1b
  have h2 : 0 ≤ p * (1 - r) := mul_nonneg hp0 (by linarith)
  have hsplit : 1 + r - 2 * r * p = (1 - p) * (1 + r) + p * (1 - r) := by ring
  rw [hsplit]
  linarith

/-- 主结果：由链数计数得到的数均聚合度等于 Carothers 方程。
`numberAverageDP` 用总重复单元数除以链数 `N_A+N_B-ξ`，其中 `ξ=2N_Ap` 是已成键数；
代入 `N_A=rN_B` 后化简即得 $(1+r)/(1+r-2rp)$。
Main result: the number-average degree of polymerization obtained by chain counting equals the
Carothers equation. `numberAverageDP` divides the total repeat-unit count by the chain count
`N_A+N_B-ξ`, where `ξ=2N_Ap` is the number of bonds formed; substituting `N_A=rN_B` and
simplifying gives $(1+r)/(1+r-2rp)$. -/
theorem xn_from_counts {NA NB r p : ℝ} (hNB : 0 < NB) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hNA : NA = r * NB) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    numberAverageDP NA NB (extentOfConversion NA p) = carothersDP r p := by
  subst hNA
  have hNBne : NB ≠ 0 := ne_of_gt hNB
  have hden : 1 + r - 2 * r * p ≠ 0 := ne_of_gt (carothers_denom_pos hr0 hr1 hp0 hp1)
  unfold numberAverageDP chainCount extentOfConversion carothersDP
  field_simp
  ring

/-- 化学计量平衡 $r=1$ 时 Carothers 方程退化为 $X_n=1/(1-p)$。
At stoichiometric balance $r=1$ the Carothers equation reduces to $X_n=1/(1-p)$. -/
theorem carothers_balanced {p : ℝ} (hp1 : p < 1) : carothersDP 1 p = 1 / (1 - p) := by
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  unfold carothersDP
  rw [show (1 : ℝ) + 1 - 2 * 1 * p = 2 * (1 - p) by ring, htwo]
  field_simp

/-- 化学计量比的一致性：若 `N_A=rN_B` 且 `N_B≠0`，则 `stoichRatio N_A N_B = r`。
Consistency of the stoichiometric ratio: if `N_A=rN_B` with `N_B≠0`, then
`stoichRatio N_A N_B = r`. -/
theorem stoichRatio_eq {NA NB r : ℝ} (hNB : NB ≠ 0) (hNA : NA = r * NB) :
    stoichRatio NA NB = r := by
  subst hNA
  unfold stoichRatio
  field_simp

/-! ## Flory 分布的一阶与二阶矩
First and second moments of the Flory distribution. -/

/-- $\sum_{n\ge0}(n+1)p^n=1/(1-p)^2$。
$\sum_{n\ge0}(n+1)p^n=1/(1-p)^2$. -/
theorem hasSum_succ_mul_geometric {p : ℝ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * p ^ n) (1 / (1 - p) ^ 2) := by
  have hp1 : p < 1 := by
    rw [Real.norm_eq_abs] at hp
    exact lt_of_le_of_lt (le_abs_self p) hp
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₃ : HasSum (fun n : ℕ => (n : ℝ) * p ^ n + p ^ n) (p / (1 - p) ^ 2 + (1 - p)⁻¹) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hp).add (hasSum_geometric_of_norm_lt_one hp)
  have hval : p / (1 - p) ^ 2 + (1 - p)⁻¹ = 1 / (1 - p) ^ 2 := by
    field_simp
    ring
  rw [hval] at h₃
  have hfun : (fun n : ℕ => (n : ℝ) * p ^ n + p ^ n) = fun n : ℕ => ((n : ℝ) + 1) * p ^ n := by
    funext n
    ring
  rw [hfun] at h₃
  exact h₃

/-- $\sum_{n\ge0}(n+1)^2p^n=(1+p)/(1-p)^3$，由二项式系数矩
$\sum_{n\ge0}\binom{n+2}{2}p^n=1/(1-p)^3$ 与一阶矩相减得到。
$\sum_{n\ge0}(n+1)^2p^n=(1+p)/(1-p)^3$, obtained from the binomial-coefficient moment
$\sum_{n\ge0}\binom{n+2}{2}p^n=1/(1-p)^3$ minus the first moment. -/
theorem hasSum_succ_sq_mul_geometric {p : ℝ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * p ^ n) ((1 + p) / (1 - p) ^ 3) := by
  have hp1 : p < 1 := by
    rw [Real.norm_eq_abs] at hp
    exact lt_of_le_of_lt (le_abs_self p) hp
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₁ : HasSum (fun n : ℕ => ((n + 2).choose 2 : ℝ) * p ^ n) (1 / (1 - p) ^ 3) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 2 hp
  have h₂ : HasSum (fun n : ℕ => ((n : ℝ) + 1) * p ^ n) (1 / (1 - p) ^ 2) :=
    hasSum_succ_mul_geometric hp
  have h₃ : HasSum (fun n : ℕ => 2 * (((n + 2).choose 2 : ℝ) * p ^ n) - ((n : ℝ) + 1) * p ^ n)
      (2 * (1 / (1 - p) ^ 3) - 1 / (1 - p) ^ 2) :=
    (h₁.mul_left 2).sub h₂
  have hval : 2 * (1 / (1 - p) ^ 3) - 1 / (1 - p) ^ 2 = (1 + p) / (1 - p) ^ 3 := by
    field_simp
    ring
  rw [hval] at h₃
  have hfun : (fun n : ℕ => 2 * (((n + 2).choose 2 : ℝ) * p ^ n) - ((n : ℝ) + 1) * p ^ n)
      = fun n : ℕ => ((n : ℝ) + 1) ^ 2 * p ^ n := by
    funext n
    rw [Nat.cast_choose_two ℝ]
    push_cast
    ring
  rw [hfun] at h₃
  exact h₃

/-- Flory 数均分数之和为 1：$\sum_{n\ge0}(1-p)p^n=1$。
The Flory number fractions sum to one: $\sum_{n\ge0}(1-p)p^n=1$. -/
theorem floryNumberFraction_sum {p : ℝ} (hp : ‖p‖ < 1) :
    ∑' n : ℕ, floryNumberFraction p n = 1 := by
  have hp1 : p < 1 := by
    rw [Real.norm_eq_abs] at hp
    exact lt_of_le_of_lt (le_abs_self p) hp
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₂ : HasSum (fun n : ℕ => (1 - p) * p ^ n) ((1 - p) * (1 - p)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hp).mul_left (1 - p)
  have hval : (1 - p) * (1 - p)⁻¹ = 1 := by field_simp
  rw [hval] at h₂
  have hfun : (fun n : ℕ => (1 - p) * p ^ n) = fun n : ℕ => floryNumberFraction p n := rfl
  rw [hfun] at h₂
  exact h₂.tsum_eq

/-- Flory 重量分数之和为 1：$\sum_{n\ge0}(n+1)(1-p)^2p^n=1$，故 `floryWeightAverage` 确实是归一化重量分布的一阶矩。
The Flory weight fractions sum to one, $\sum_{n\ge0}(n+1)(1-p)^2p^n=1$, so `floryWeightAverage` is
indeed the first moment of a normalized weight distribution. -/
theorem floryWeightFraction_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑' n : ℕ, floryWeightFraction p n = 1 := by
  have hp : ‖p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    linarith
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₂ : HasSum (fun n : ℕ => (1 - p) ^ 2 * (((n : ℝ) + 1) * p ^ n))
      ((1 - p) ^ 2 * (1 / (1 - p) ^ 2)) :=
    (hasSum_succ_mul_geometric hp).mul_left ((1 - p) ^ 2)
  have hval : (1 - p) ^ 2 * (1 / (1 - p) ^ 2) = 1 := by
    field_simp
  rw [hval] at h₂
  have hfun : (fun n : ℕ => (1 - p) ^ 2 * (((n : ℝ) + 1) * p ^ n))
      = fun n : ℕ => floryWeightFraction p n := by
    funext n
    unfold floryWeightFraction
    ring
  rw [hfun] at h₂
  exact h₂.tsum_eq

/-- Flory 数均分布的一阶矩为 $1/(1-p)$，即 $r=1$ 时的数均聚合度。
The first moment of the Flory number distribution is $1/(1-p)$, the number-average degree of
polymerization at $r=1$. -/
theorem floryNumberAverage_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    floryNumberAverage p = 1 / (1 - p) := by
  have hp : ‖p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    linarith
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₂ : HasSum (fun n : ℕ => (1 - p) * (((n : ℝ) + 1) * p ^ n)) ((1 - p) * (1 / (1 - p) ^ 2)) :=
    (hasSum_succ_mul_geometric hp).mul_left (1 - p)
  have hval : (1 - p) * (1 / (1 - p) ^ 2) = 1 / (1 - p) := by
    field_simp
  rw [hval] at h₂
  have hfun : (fun n : ℕ => (1 - p) * (((n : ℝ) + 1) * p ^ n))
      = fun n : ℕ => ((n : ℝ) + 1) * floryNumberFraction p n := by
    funext n
    unfold floryNumberFraction
    ring
  rw [hfun] at h₂
  exact h₂.tsum_eq

/-- Flory 重量分布的一阶矩为 $(1+p)/(1-p)$，即重量平均聚合度 $X_w$。
The first moment of the Flory weight distribution is $(1+p)/(1-p)$, the weight-average degree of
polymerization $X_w$. -/
theorem floryWeightAverage_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    floryWeightAverage p = (1 + p) / (1 - p) := by
  have hp : ‖p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    linarith
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  have h₂ : HasSum (fun n : ℕ => (1 - p) ^ 2 * (((n : ℝ) + 1) ^ 2 * p ^ n))
      ((1 - p) ^ 2 * ((1 + p) / (1 - p) ^ 3)) :=
    (hasSum_succ_sq_mul_geometric hp).mul_left ((1 - p) ^ 2)
  have hval : (1 - p) ^ 2 * ((1 + p) / (1 - p) ^ 3) = (1 + p) / (1 - p) := by
    field_simp
  rw [hval] at h₂
  have hfun : (fun n : ℕ => (1 - p) ^ 2 * (((n : ℝ) + 1) ^ 2 * p ^ n))
      = fun n : ℕ => ((n : ℝ) + 1) * floryWeightFraction p n := by
    funext n
    unfold floryWeightFraction
    ring
  rw [hfun] at h₂
  exact h₂.tsum_eq

/-- 理想分散度：$X_w/X_n=1+p$。
The ideal dispersity: $X_w/X_n=1+p$. -/
theorem dispersity_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : dispersity p = 1 + p := by
  have hpne : (1 : ℝ) - p ≠ 0 := by linarith
  unfold dispersity
  rw [floryWeightAverage_eq hp0 hp1, floryNumberAverage_eq hp0 hp1]
  field_simp

/-! ## 极限行为
Limit behaviour. -/

/-- $X_n\to\infty$ 当 $p\to1^-$（$r=1$）：$1/(1-p)$ 在 $p\to1^-$ 时沿 $\mathbb{N}$ 趋于无穷。
$X_n\to\infty$ as $p\to1^-$ at $r=1$: $1/(1-p)$ diverges as $p\to1^-$. -/
theorem tendsto_xn_atTop :
    Tendsto (fun p : ℝ => carothersDP 1 p) (nhdsWithin (1 : ℝ) (Set.Iio 1)) atTop := by
  have hinv : Tendsto (fun p : ℝ => (1 - p)⁻¹) (nhdsWithin (1 : ℝ) (Set.Iio 1)) atTop := by
    have hsub : Tendsto (fun p : ℝ => 1 - p) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hbase : Tendsto (fun p : ℝ => (1 : ℝ) - p) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using hbase.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hplt
        have hplt' : p < 1 := hplt
        exact sub_pos.mpr hplt'
    exact tendsto_inv_nhdsGT_zero.comp hsub
  refine Tendsto.congr' ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with p hplt
  rw [carothers_balanced hplt, one_div]

/-- 失衡进料时 $p\to1^-$ 的极限是有限的 $(1+r)/(1-r)$：卡片中 $X_n\to\infty$ 的结论只对 $r=1$ 成立，
`tendsto_xn_atTop` 也只在 $r=1$ 时陈述。
At imbalanced feed the limit as $p\to1^-$ is the finite value $(1+r)/(1-r)$: the card's divergence
statement $X_n\to\infty$ holds only at $r=1$, and `tendsto_xn_atTop` is stated at $r=1$ only. -/
theorem tendsto_xn_finite {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun p : ℝ => carothersDP r p) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds ((1 + r) / (1 - r))) := by
  have hden : (1 : ℝ) + r - 2 * r * 1 ≠ 0 := by
    have h : (1 : ℝ) + r - 2 * r * 1 = 1 - r := by ring
    rw [h]
    linarith
  have hcont : ContinuousAt (fun p : ℝ => (1 + r) / (1 + r - 2 * r * p)) 1 := by
    refine ContinuousAt.div continuousAt_const ?_ hden
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  have hlim : Tendsto (fun p : ℝ => (1 + r) / (1 + r - 2 * r * p))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((1 + r) / (1 + r - 2 * r * 1))) :=
    hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)) (a := (1 : ℝ)))
  have hval : (1 + r) / (1 + r - 2 * r * 1) = (1 + r) / (1 - r) := by
    rw [show (1 : ℝ) + r - 2 * r * 1 = 1 - r by ring]
  rw [hval] at hlim
  simpa [carothersDP] using hlim

/-- $X_w/X_n\to2$ 当 $p\to1^-$（在 $0<p<1$ 内趋近）。
$X_w/X_n\to2$ as $p\to1^-$ within $0<p<1$. -/
theorem tendsto_dispersity :
    Tendsto (fun p : ℝ => dispersity p) (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds 2) := by
  have hbase : Tendsto (fun p : ℝ => (1 : ℝ) + p) (nhds (1 : ℝ)) (nhds (1 + 1)) :=
    (continuous_const.add continuous_id).tendsto 1
  have h : Tendsto (fun p : ℝ => (1 : ℝ) + p) (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds 2) := by
    have h' : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h'] at hbase
    exact hbase.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (dispersity_eq (le_of_lt hp.1) hp.2).symm

end

end Carothers
