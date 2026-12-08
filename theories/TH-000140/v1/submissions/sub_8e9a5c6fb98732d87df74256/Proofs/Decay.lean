/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Proofs/Decay.lean — Theory Card 的主结论：单核衰变概率、二项分布、均值、方差、
  Fano 因子与平均存活数。

  【中文】证明路线：由 `HasLaw (τ i) (expMeasure lam) P` 与 `cdf_expMeasure_eq` 得到
  每个核素在时刻 `t` 前的衰变概率 $1-e^{-\lambda t}$；把等待时间用可测函数
  $x\mapsto\mathbf 1[x\le t]$ 复合，得到每个衰变指示服从 `Ber(1,0,p)`，且由
  `iIndepFun.comp` 保持相互独立；`iIndepFun.hasLaw_pi` 给出联合分布为乘积 Bernoulli
  测度，再由 `hasLaw_pi_bernoulli_sum` 得到衰变计数服从 `Bin(N, p)`。点概率、均值
  （Mathlib `integral_of_hasLaw_binomial`）、方差（`variance_binomial`）、Fano 因子与
  平均存活数都由该分布律导出。本模块还给出均值恒正的刻画、亚 Poisson 性质以及
  Fano 因子随时间的单调性与极限，以及与共享 kernel 一级半衰期定义的衔接。

  【English】Proof route: `HasLaw (τ i) (expMeasure lam) P` and `cdf_expMeasure_eq` give
  the per-nucleus decay probability $1-e^{-\lambda t}$ by time `t`; composing the waiting
  time with the measurable map $x\mapsto\mathbf 1[x\le t]$ shows that each decay indicator
  has law `Ber(1,0,p)`, and independence is preserved by `iIndepFun.comp`;
  `iIndepFun.hasLaw_pi` gives the joint law as a product Bernoulli measure, and
  `hasLaw_pi_bernoulli_sum` shows that the decay count has law `Bin(N, p)`. Point
  probabilities, the mean (Mathlib's `integral_of_hasLaw_binomial`), the variance
  (`variance_binomial`), the Fano factor, and the mean surviving count all follow from this
  law. The module also records the characterization of a positive mean, the sub-Poisson
  property, the monotonicity and limits of the Fano factor in time, and a bridge to the
  shared kernel's first-order half-life definition.
-/
import Proofs.Moments
import Mathlib.Order.Filter.AtTopBot.Field

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open scoped Topology
open MeasureTheory Measure Set Filter ProbabilityTheory

namespace DECAYSTAT

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ} {P : Measure Ω} {τ : Fin N → Ω → ℝ}

/-! ### 单个核素：指数分布的衰变概率
    One nucleus: decay probability under the exponential law -/

/-- 指数测度下指示函数 $x\mapsto\mathbf 1[x\le t]$ 服从参数为 `decayProbI` 的 Bernoulli 分布。
    Under the exponential measure, the indicator $x\mapsto\mathbf 1[x\le t]$ has the
    Bernoulli law with parameter `decayProbI`. -/
theorem expMeasure_indicator_hasLaw (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun x : ℝ => if x ≤ t then (1 : ℕ) else 0)
      (Ber(1, 0, decayProbI lam hlam.le ht)) (expMeasure lam) := by
  have hprob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hc : (expMeasure lam).real (Iic t) = decayProb lam t := by
    rw [← cdf_eq_real]
    rw [cdf_expMeasure_eq hlam]
    simp only [ht, ite_true]
    rfl
  have hms : MeasurableSet (Iic t) := measurableSet_Iic
  have h := hasLaw_indicator_one_bernoulliMeasure (P := expMeasure lam) (M := ℕ) (s := Iic t)
    hms.nullMeasurableSet
  have hb : ∀ q : I, (q : ℝ) = decayProb lam t →
      Ber((1 : ℕ), 0, q) = Ber((1 : ℕ), 0, decayProbI lam hlam.le ht) :=
    fun q hq => congrArg _ (Subtype.ext hq)
  have h' : HasLaw ((Iic t).indicator (1 : ℝ → ℕ))
      (Ber(1, 0, decayProbI lam hlam.le ht)) (expMeasure lam) :=
    ⟨h.aemeasurable, h.map_eq.trans (hb _ hc)⟩
  exact h'.congr (Eventually.of_forall fun x => by simp [Set.indicator])

/-- 指数分布在 $(-\infty,t]$ 上的质量为 $1-e^{-\lambda t}$（`t ≥ 0`）。
    The exponential mass of $(-\infty,t]$ is $1-e^{-\lambda t}$ (for `t ≥ 0`). -/
theorem expMeasure_Iic (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure lam) (Iic t) = ENNReal.ofReal (decayProb lam t) := by
  have hprob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
  congr 1
  show (expMeasure lam).real (Iic t) = decayProb lam t
  rw [← cdf_eq_real]
  rw [cdf_expMeasure_eq hlam]
  simp only [ht, ite_true]
  rfl

/-- 指数分布在 $(t,\infty)$ 上的质量为 $e^{-\lambda t}$（`t ≥ 0`）。
    The exponential mass of $(t,\infty)$ is $e^{-\lambda t}$ (for `t ≥ 0`). -/
theorem expMeasure_Ioi (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure lam) (Ioi t) = ENNReal.ofReal (survivalProb lam t) := by
  have hprob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    expMeasure_Iic hlam ht, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (decayProb_nonneg hlam.le ht), one_sub_decayProb]

/-- Theory Card：每个核素在时刻 `t` 前的衰变概率为 $1-e^{-\lambda t}$。
    Theory Card: each nucleus has decay probability $1-e^{-\lambda t}$ by time `t`. -/
theorem nucleus_decayProb (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    P {ω | τ i ω ≤ t} = ENNReal.ofReal (decayProb lam t) :=
  ((h.exp_law i).measure_eq measurableSet_Iic).trans (expMeasure_Iic h.lam_pos ht)

/-- 衰变概率的实数值形式。
    Real-valued form of the per-nucleus decay probability. -/
theorem nucleus_decayProb_real (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    (P {ω | τ i ω ≤ t}).toReal = decayProb lam t := by
  rw [nucleus_decayProb h ht i, ENNReal.toReal_ofReal (decayProb_nonneg h.lam_pos.le ht)]

/-- 单个核素的存活概率为 $e^{-\lambda t}$。
    The per-nucleus survival probability is $e^{-\lambda t}$. -/
theorem nucleus_survivalProb (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    P {ω | t < τ i ω} = ENNReal.ofReal (survivalProb lam t) :=
  ((h.exp_law i).measure_eq measurableSet_Ioi).trans (expMeasure_Ioi h.lam_pos ht)

/-- 存活概率的实数值形式。
    Real-valued form of the per-nucleus survival probability. -/
theorem nucleus_survivalProb_real (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    (P {ω | t < τ i ω}).toReal = survivalProb lam t := by
  rw [nucleus_survivalProb h ht i, ENNReal.toReal_ofReal (survivalProb_nonneg lam t)]

/-! ### 衰变计数的二项分布
    The binomial law of the decay count -/

/-- 每个衰变指示服从参数为 `decayProbI` 的 Bernoulli 分布。
    Each decay indicator has the Bernoulli law with parameter `decayProbI`. -/
theorem decayIndicator_hasLaw (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasLaw (decayIndicator τ t i) (Ber(1, 0, decayProbI lam h.lam_pos.le ht)) P :=
  (expMeasure_indicator_hasLaw h.lam_pos ht).fun_comp (h.exp_law i)

/-- 衰变指示相互独立。
    The decay indicators are mutually independent. -/
theorem decayIndicator_indep (h : DecayProcess lam P τ) (t : ℝ) :
    iIndepFun (fun i => decayIndicator τ t i) P := by
  have hms : MeasurableSet {x : ℝ | x ≤ t} := measurableSet_Iic
  exact h.indep.comp (fun _ x => if x ≤ t then (1 : ℕ) else 0)
    (fun _ => Measurable.ite (p := fun x : ℝ => x ≤ t) hms measurable_const measurable_const)

/-- Theory Card：衰变计数 $D(t)$ 服从二项分布 $\mathrm{Bin}(N,p)$，$p=1-e^{-\lambda t}$
    （以 Mathlib 的 `HasLaw` 表述）。
    Theory Card: the decay count $D(t)$ has the binomial law $\mathrm{Bin}(N,p)$ with
    $p=1-e^{-\lambda t}$ (stated with Mathlib's `HasLaw`). -/
theorem decayCount_hasLaw_binomial (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (decayCount τ t) (Bin(N, decayProbI lam h.lam_pos.le ht)) P :=
  (hasLaw_pi_bernoulli_sum N _).fun_comp
    (iIndepFun.hasLaw_pi (fun i => decayIndicator_hasLaw h ht i) (decayIndicator_indep h t))

/-- 实数值衰变计数服从实数值二项分布。
    The real-valued decay count has the real-valued binomial law. -/
theorem decayCountReal_hasLaw_binomial (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => (decayCount τ t ω : ℝ)) (Bin(ℝ, N, decayProbI lam h.lam_pos.le ht)) P :=
  (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) measurable_from_nat.aemeasurable).fun_comp
    (decayCount_hasLaw_binomial h ht)

/-- 二项点概率的一般形式（对所有 `k : ℕ` 成立；`k > N` 时两边都为零）。
    General form of the binomial point probabilities (valid for all `k : ℕ`;
    both sides vanish when `k > N`). -/
theorem decayCount_prob_eq (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    P {ω | decayCount τ t ω = k}
      = ENNReal.ofReal ((N.choose k : ℝ) * ((decayProbI lam h.lam_pos.le ht : I) : ℝ) ^ k
          * (1 - ((decayProbI lam h.lam_pos.le ht : I) : ℝ)) ^ (N - k)) := by
  calc P {ω | decayCount τ t ω = k}
      = Bin(N, decayProbI lam h.lam_pos.le ht) {k} :=
        (decayCount_hasLaw_binomial h ht).measure_eq (measurableSet_singleton k)
    _ = _ := binomial_singleton N k _

/-- Theory Card：对 $k=0,\ldots,N$，
    $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$，$p=1-e^{-\lambda t}$。
    Theory Card: for $k=0,\ldots,N$,
    $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$ with $p=1-e^{-\lambda t}$. -/
theorem decayCount_prob (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (k : Fin (N + 1)) :
    P {ω | decayCount τ t ω = (k : ℕ)}
      = ENNReal.ofReal ((N.choose (k : ℕ) : ℝ) * decayProb lam t ^ (k : ℕ)
          * survivalProb lam t ^ (N - (k : ℕ))) := by
  rw [decayCount_prob_eq h ht (k : ℕ), coe_decayProbI, ← one_sub_decayProb]

/-- Theory Card 点概率公式的自然数下标形式：对满足 $k\le N$ 的 `k : ℕ` 成立。
    Natural-number index form of the Theory Card point probabilities:
    valid for `k : ℕ` with $k\le N$. -/
theorem decayCount_prob_of_le (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : k ≤ N) :
    P {ω | decayCount τ t ω = k}
      = ENNReal.ofReal ((N.choose k : ℝ) * decayProb lam t ^ k
          * survivalProb lam t ^ (N - k)) :=
  decayCount_prob h ht ⟨k, lt_of_le_of_lt hk (lt_add_one N)⟩

/-- 点概率的实数值形式。
    Real-valued form of the point probabilities. -/
theorem decayCount_prob_real (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : k ≤ N) :
    (P {ω | decayCount τ t ω = k}).toReal
      = (N.choose k : ℝ) * decayProb lam t ^ k * survivalProb lam t ^ (N - k) := by
  rw [decayCount_prob_of_le h ht hk,
    ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (decayProb_nonneg h.lam_pos.le ht) _))
      (pow_nonneg (survivalProb_nonneg lam t) _))]

/-! ### 均值、方差、Fano 因子与平均存活数
    Mean, variance, Fano factor, and mean surviving count -/

/-- Theory Card：$\mathbb E[D(t)]=N(1-e^{-\lambda t})$。
    Theory Card: $\mathbb E[D(t)]=N(1-e^{-\lambda t})$. -/
theorem meanDecayCount_eq (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    meanDecayCount P τ t = N * decayProb lam t := by
  unfold meanDecayCount
  rw [integral_of_hasLaw_binomial (decayCountReal_hasLaw_binomial h ht), coe_decayProbI,
    mul_comm]

/-- Theory Card：$\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$。
    Theory Card: $\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$. -/
theorem varDecayCount_eq (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    varDecayCount P τ t = N * decayProb lam t * survivalProb lam t := by
  unfold varDecayCount
  rw [(decayCountReal_hasLaw_binomial h ht).variance_eq, variance_binomial, coe_decayProbI,
    ← one_sub_decayProb]

/-- Theory Card：当均值为正时 Fano 因子为 $e^{-\lambda t}$。
    Theory Card: whenever the mean is positive, the Fano factor is $e^{-\lambda t}$. -/
theorem fanoFactor_eq_survivalProb (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t)
    (hmean : 0 < meanDecayCount P τ t) :
    fanoFactor P τ t = survivalProb lam t := by
  have hnd : N * decayProb lam t ≠ 0 := by
    rw [← meanDecayCount_eq h ht]
    exact ne_of_gt hmean
  unfold fanoFactor
  rw [varDecayCount_eq h ht, meanDecayCount_eq h ht]
  exact mul_div_cancel_left₀ _ hnd

omit [MeasurableSpace Ω] in
/-- 衰变计数不超过初始核素个数。
    The decay count never exceeds the initial number of nuclei. -/
theorem decayCount_le (τ : Fin N → Ω → ℝ) (t : ℝ) (ω : Ω) : decayCount τ t ω ≤ N := by
  unfold decayCount
  calc ∑ i, decayIndicator τ t i ω ≤ ∑ _i : Fin N, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold decayIndicator
        split_ifs <;> norm_num
    _ = N := by simp

/-- Theory Card：平均存活数为 $Ne^{-\lambda t}$。
    Theory Card: the mean surviving count is $Ne^{-\lambda t}$. -/
theorem meanSurvivingCount_eq (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    meanSurvivingCount P τ t = N * survivalProb lam t := by
  have hprob : IsProbabilityMeasure P := h.prob
  have hint : Integrable (fun ω => (decayCount τ t ω : ℝ)) P :=
    (decayCountReal_hasLaw_binomial h ht).integrable (integrable_map_cast_binomial id)
  have e : (fun ω => ((N - decayCount τ t ω : ℕ) : ℝ))
      = fun ω => ((N : ℕ) : ℝ) - (decayCount τ t ω : ℝ) :=
    funext fun ω => Nat.cast_sub (decayCount_le τ t ω)
  unfold meanSurvivingCount survivingCount
  rw [e, integral_sub (integrable_const _) hint]
  rw [integral_const]
  simp [measureReal_def]
  have hm := meanDecayCount_eq h ht
  unfold meanDecayCount at hm
  rw [hm, ← one_sub_decayProb]
  ring

/-- 与共享 kernel 的衔接：在一级半衰期
    `ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife lam = log 2 / lam` 处，
    平均存活数减半为 $N/2$。
    Bridge to the shared kernel: at the first-order half-life
    `ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife lam = log 2 / lam`,
    the mean surviving count halves to $N/2$. -/
theorem meanSurvivingCount_at_firstOrderHalfLife (h : DecayProcess lam P τ) :
    meanSurvivingCount P τ (ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife lam)
      = (N : ℝ) / 2 := by
  have ht : 0 ≤ ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife lam :=
    (ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife_pos h.lam_pos).le
  have hs : survivalProb lam (ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife lam)
      = 1 / 2 := by
    unfold survivalProb ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife
    rw [mul_div_cancel₀ _ h.lam_pos.ne', Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [meanSurvivingCount_eq h ht, hs]
  ring

/-! ### 均值恒正的刻画与亚 Poisson 性质
    Positive mean and the sub-Poisson property -/

theorem decayProb_pos_iff {lam t : ℝ} (hlam : 0 < lam) : 0 < decayProb lam t ↔ 0 < t := by
  unfold decayProb survivalProb
  rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos_iff_of_pos_left hlam

theorem survivalProb_lt_one_iff {lam t : ℝ} (hlam : 0 < lam) :
    survivalProb lam t < 1 ↔ 0 < t := by
  unfold survivalProb
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos_iff_of_pos_left hlam

/-- 平均衰变计数恒正当且仅当 $N\ge 1$ 且 $t>0$。
    The mean decay count is positive exactly when $N\ge 1$ and $t>0$. -/
theorem meanDecayCount_pos_iff (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    0 < meanDecayCount P τ t ↔ 0 < N ∧ 0 < t := by
  rw [meanDecayCount_eq h ht]
  constructor
  · intro hp
    rcases (mul_pos_iff.1 hp) with ⟨hN, hd⟩ | ⟨h1, h2⟩
    · exact ⟨Nat.cast_pos.1 hN, (decayProb_pos_iff h.lam_pos).1 hd⟩
    · exfalso
      have hnn1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hnn2 : (0 : ℝ) ≤ decayProb lam t := decayProb_nonneg h.lam_pos.le ht
      nlinarith
  · rintro ⟨hN, ht0⟩
    exact mul_pos (Nat.cast_pos.2 hN) ((decayProb_pos_iff h.lam_pos).2 ht0)

/-- 只要 $N\ge 1$ 且 $t>0$，均值就恒正（便于直接引用 Fano 因子定理）。
    Whenever $N\ge 1$ and $t>0$, the mean is positive
    (a convenient side condition for the Fano factor theorem). -/
theorem meanDecayCount_pos_of_pos (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 < t)
    (hN : 0 < N) : 0 < meanDecayCount P τ t :=
  (meanDecayCount_pos_iff h ht.le).2 ⟨hN, ht⟩

/-- 亚 Poisson：$t>0$ 且均值为正时方差严格小于均值（计数不是 Poisson 计数）。
    Sub-Poisson: for $t>0$ with positive mean, the variance is strictly smaller than the
    mean (the counting is not Poisson counting). -/
theorem varDecayCount_lt_meanDecayCount (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 < t)
    (hmean : 0 < meanDecayCount P τ t) :
    varDecayCount P τ t < meanDecayCount P τ t := by
  rw [varDecayCount_eq h ht.le, meanDecayCount_eq h ht.le]
  have h1 : 0 < N * decayProb lam t := by
    rw [← meanDecayCount_eq h ht.le]
    exact hmean
  simpa [mul_one] using mul_lt_mul_of_pos_left ((survivalProb_lt_one_iff h.lam_pos).2 ht) h1

theorem varDecayCount_nonneg (P : Measure Ω) (τ : Fin N → Ω → ℝ) (t : ℝ) :
    0 ≤ varDecayCount P τ t := variance_nonneg _ _

/-- 方差不超过均值（$0\le t$），即 Fano 因子不超过 $1$。
    The variance is at most the mean ($0\le t$), i.e. the Fano factor is at most $1$. -/
theorem varDecayCount_le_meanDecayCount (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    varDecayCount P τ t ≤ meanDecayCount P τ t := by
  rw [varDecayCount_eq h ht, meanDecayCount_eq h ht]
  exact mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg N) (decayProb_nonneg h.lam_pos.le ht))
    (survivalProb_le_one h.lam_pos.le ht)

/-! ### Fano 因子随时间的变化
    Time dependence of the Fano factor -/

/-- Theory Card 描述：Fano 因子随时间（等价地，随存活概率下降）单调不增。
    Theory Card description: the Fano factor is nonincreasing in time
    (equivalently, as the survival probability decreases). -/
theorem fanoFactor_antitone (h : DecayProcess lam P τ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : t₁ ≤ t₂) (hm₁ : 0 < meanDecayCount P τ t₁) (hm₂ : 0 < meanDecayCount P τ t₂) :
    fanoFactor P τ t₂ ≤ fanoFactor P τ t₁ := by
  rw [fanoFactor_eq_survivalProb h ht₁ hm₁, fanoFactor_eq_survivalProb h (ht₁.trans ht₂) hm₂]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ht₂ h.lam_pos.le))

/-- Theory Card 描述：Fano 因子随时间严格递减。
    Theory Card description: the Fano factor is strictly decreasing in time. -/
theorem fanoFactor_strictAnti (h : DecayProcess lam P τ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : t₁ < t₂) (hm₁ : 0 < meanDecayCount P τ t₁) (hm₂ : 0 < meanDecayCount P τ t₂) :
    fanoFactor P τ t₂ < fanoFactor P τ t₁ := by
  rw [fanoFactor_eq_survivalProb h ht₁ hm₁,
    fanoFactor_eq_survivalProb h (ht₁.trans ht₂.le) hm₂]
  exact Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left ht₂ h.lam_pos))

/-- Fano 因子在均值为正时恒正且不超过 $1$。
    With positive mean, the Fano factor is positive and at most $1$. -/
theorem fanoFactor_pos_le_one (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t)
    (hmean : 0 < meanDecayCount P τ t) :
    0 < fanoFactor P τ t ∧ fanoFactor P τ t ≤ 1 := by
  rw [fanoFactor_eq_survivalProb h ht hmean]
  exact ⟨survivalProb_pos lam t, survivalProb_le_one h.lam_pos.le ht⟩

/-- Fano 因子在 $t>0$ 时严格小于 $1$。
    The Fano factor is strictly below $1$ for $t>0$. -/
theorem fanoFactor_lt_one (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 < t)
    (hmean : 0 < meanDecayCount P τ t) : fanoFactor P τ t < 1 := by
  rw [fanoFactor_eq_survivalProb h ht.le hmean]
  exact (survivalProb_lt_one_iff h.lam_pos).2 ht

theorem tendsto_survivalProb_atTop (hlam : 0 < lam) :
    Tendsto (survivalProb lam) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop).const_mul_atTop hlam
  have h2 : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot := tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

theorem tendsto_survivalProb_nhdsWithin_zero (lam : ℝ) :
    Tendsto (survivalProb lam) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (survivalProb lam) := by
    unfold survivalProb
    fun_prop
  have h0 : survivalProb lam 0 = 1 := by
    unfold survivalProb
    simp
  convert hcont.continuousWithinAt.tendsto using 1
  rw [h0]

/-- Theory Card 描述：当 $N\ge 1$ 时，Fano 因子随 $t\to\infty$ 趋于 $0$。
    Theory Card description: for $N\ge 1$, the Fano factor tends to $0$ as $t\to\infty$. -/
theorem fanoFactor_tendsto_atTop_zero (h : DecayProcess lam P τ) (hN : 0 < N) :
    Tendsto (fanoFactor P τ) atTop (𝓝 0) := by
  have heq : (fanoFactor P τ) =ᶠ[atTop] survivalProb lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact fanoFactor_eq_survivalProb h ht.le (meanDecayCount_pos_of_pos h ht hN)
  exact (tendsto_survivalProb_atTop h.lam_pos).congr' heq.symm

/-- Theory Card 描述：当 $N\ge 1$ 时，Fano 因子在 $t\to 0^+$ 处趋于 $1$。
    Theory Card description: for $N\ge 1$, the Fano factor tends to $1$ as $t\to 0^+$. -/
theorem fanoFactor_tendsto_nhdsWithin_zero_one (h : DecayProcess lam P τ) (hN : 0 < N) :
    Tendsto (fanoFactor P τ) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fanoFactor P τ) =ᶠ[𝓝[>] 0] survivalProb lam := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fanoFactor_eq_survivalProb h ht.le (meanDecayCount_pos_of_pos h ht hN)
  exact (tendsto_survivalProb_nhdsWithin_zero lam).congr' heq.symm

end DECAYSTAT
