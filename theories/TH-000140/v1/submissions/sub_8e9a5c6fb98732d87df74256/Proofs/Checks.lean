/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Proofs/Checks.lean — 非空性与非平凡性检查。

  【中文】本模块给出：
  * 典型模型实例 `canonicalDecayProcess`：乘积概率空间
    $(\mathbb R^N,\bigotimes_i\text{expMeasure}(\lambda))$ 上的坐标投影满足
    `DecayProcess` 的全部字段，说明模型的假设可满足（主定理不是空真）；
  * 数值检查：取 $N=2$、$\lambda=1$、$t=\ln 2$（此时 $p=1-e^{-\ln 2}=1/2$），
    由主定理算得 $\Pr[D=1]=1/2$、$\mathbb E[D]=1$、$\operatorname{Var}[D]=1/2$、
    Fano 因子 $=1/2$、平均存活数 $=1$，且 $\operatorname{Var}[D]\ne\mathbb E[D]$（严格亚 Poisson）；
  * 假设必要性（独立性）：两个等待时间完全相同的核素各自都服从指数分布，但
    $\Pr[D=1]=0\ne 1/2$，说明去掉“相互独立”后二项分布公式失效；
  * 假设必要性（相同衰变常数）：两个相互独立、但衰变常数分别为 $\ln 2$ 与 $\ln 4$
    的核素各自都服从指数分布，但 $D(1)$ 不服从任何二项分布 $\mathrm{Bin}(2,q)$。

  【English】This module provides:
  * the canonical instance `canonicalDecayProcess`: the coordinate projections on the product
    probability space $(\mathbb R^N,\bigotimes_i\text{expMeasure}(\lambda))$ satisfy every
    field of `DecayProcess`, so the model hypotheses are satisfiable (the main theorems are
    not vacuously true);
  * numerical checks: with $N=2$, $\lambda=1$, $t=\ln 2$ (so $p=1-e^{-\ln 2}=1/2$), the main
    theorems give $\Pr[D=1]=1/2$, $\mathbb E[D]=1$, $\operatorname{Var}[D]=1/2$, Fano factor
    $=1/2$, mean surviving count $=1$, and $\operatorname{Var}[D]\ne\mathbb E[D]$
    (strictly sub-Poisson);
  * necessity of independence: two nuclei with identical waiting times each satisfy the
    exponential law, yet $\Pr[D=1]=0\ne 1/2$, so the binomial formula fails without
    mutual independence;
  * necessity of the common decay constant: two mutually independent nuclei with decay
    constants $\ln 2$ and $\ln 4$ each satisfy an exponential law, yet $D(1)$ follows no
    binomial distribution $\mathrm{Bin}(2,q)$.
-/
import Proofs.Decay
import Mathlib.Tactic.NormNum

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open scoped Topology
open MeasureTheory Measure Set Filter ProbabilityTheory

namespace DECAYSTAT

namespace Checks

/-! ### 典型模型实例
    The canonical instance -/

/-- 典型模型：$N$ 个相互独立的指数等待时间满足 `DecayProcess` 的全部假设。
    The canonical model: $N$ mutually independent exponential waiting times satisfy all
    hypotheses of `DecayProcess`. -/
theorem canonicalDecayProcess (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    DecayProcess lam (canonicalMeasure N lam) (canonicalWaiting N) := by
  have hprob : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hprobpi : IsProbabilityMeasure (canonicalMeasure N lam) :=
    Measure.pi.instIsProbabilityMeasure _
  refine ⟨hlam, hprobpi, ?_, ?_⟩
  · intro i
    have h1 : HasLaw (Function.eval i)
        ((canonicalMeasure N lam).map (Function.eval i)) (canonicalMeasure N lam) :=
      hasLaw_map (measurable_pi_apply i).aemeasurable
    unfold canonicalMeasure at h1
    rw [(measurePreserving_eval (fun _ : Fin N => expMeasure lam) i).map_eq] at h1
    exact h1
  · exact iIndepFun_pi fun _ => aemeasurable_id

/-! ### 数值检查：$N=2$，$\lambda=1$，$t=\ln 2$
    Numerical checks: $N=2$, $\lambda=1$, $t=\ln 2$ -/

theorem logTwo_pos : 0 < Real.log 2 := by
  exact Real.log_pos (by norm_num)

theorem exp_neg_logTwo : Real.exp (-(1 * Real.log 2)) = 1 / 2 := by
  rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem decayProb_one_logTwo : decayProb 1 (Real.log 2) = 1 / 2 := by
  unfold decayProb survivalProb
  rw [exp_neg_logTwo]
  norm_num

theorem survivalProb_one_logTwo : survivalProb 1 (Real.log 2) = 1 / 2 := by
  unfold survivalProb
  rw [exp_neg_logTwo]

/-- 具体实例：两个核素、衰变常数 $1$。
    Concrete instance: two nuclei with decay constant $1$. -/
theorem canonicalTwo : DecayProcess 1 (canonicalMeasure 2 1) (canonicalWaiting 2) :=
  canonicalDecayProcess 2 (by norm_num)

theorem logTwo_nonneg : 0 ≤ Real.log 2 := logTwo_pos.le

/-- 检查 1（单核衰变概率）：$p=1-e^{-\ln 2}=1/2$。
    Check 1 (per-nucleus decay probability): $p=1-e^{-\ln 2}=1/2$. -/
theorem check_nucleus_decayProb :
    (canonicalMeasure 2 1) {ω | canonicalWaiting 2 0 ω ≤ Real.log 2}
      = ENNReal.ofReal (1 / 2) := by
  rw [nucleus_decayProb canonicalTwo logTwo_nonneg 0, decayProb_one_logTwo]

/-- 检查 2（二项点概率）：$\Pr[D=1]=\binom{2}{1}(1/2)(1/2)=1/2$。
    Check 2 (binomial point probability): $\Pr[D=1]=\binom{2}{1}(1/2)(1/2)=1/2$. -/
theorem check_decayCount_prob_one :
    (canonicalMeasure 2 1) {ω | decayCount (canonicalWaiting 2) (Real.log 2) ω = 1}
      = ENNReal.ofReal (1 / 2) := by
  rw [decayCount_prob_of_le canonicalTwo logTwo_nonneg (by norm_num), decayProb_one_logTwo,
    survivalProb_one_logTwo]
  norm_num

/-- 检查 2b（全部点概率之和为 $1$）：$\Pr[D=0]=\Pr[D=2]=1/4$。
    Check 2b (total probability): $\Pr[D=0]=\Pr[D=2]=1/4$. -/
theorem check_decayCount_prob_zero :
    (canonicalMeasure 2 1) {ω | decayCount (canonicalWaiting 2) (Real.log 2) ω = 0}
      = ENNReal.ofReal (1 / 4) := by
  rw [decayCount_prob_of_le canonicalTwo logTwo_nonneg (by norm_num), decayProb_one_logTwo,
    survivalProb_one_logTwo]
  norm_num

theorem check_decayCount_prob_two :
    (canonicalMeasure 2 1) {ω | decayCount (canonicalWaiting 2) (Real.log 2) ω = 2}
      = ENNReal.ofReal (1 / 4) := by
  rw [decayCount_prob_of_le canonicalTwo logTwo_nonneg (by norm_num), decayProb_one_logTwo,
    survivalProb_one_logTwo]
  norm_num

/-- 检查 3（均值）：$\mathbb E[D]=2\cdot(1/2)=1$。
    Check 3 (mean): $\mathbb E[D]=2\cdot(1/2)=1$. -/
theorem check_mean :
    meanDecayCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) = 1 := by
  rw [meanDecayCount_eq canonicalTwo logTwo_nonneg, decayProb_one_logTwo]
  norm_num

theorem check_mean_pos :
    0 < meanDecayCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) := by
  rw [check_mean]
  norm_num

/-- 检查 4（方差）：$\operatorname{Var}[D]=2\cdot(1/2)\cdot(1/2)=1/2$。
    Check 4 (variance): $\operatorname{Var}[D]=2\cdot(1/2)\cdot(1/2)=1/2$. -/
theorem check_variance :
    varDecayCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) = 1 / 2 := by
  rw [varDecayCount_eq canonicalTwo logTwo_nonneg, decayProb_one_logTwo,
    survivalProb_one_logTwo]
  ring

/-- 检查 5（Fano 因子）：$(1/2)/1=1/2=e^{-\ln 2}$。
    Check 5 (Fano factor): $(1/2)/1=1/2=e^{-\ln 2}$. -/
theorem check_fanoFactor :
    fanoFactor (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) = 1 / 2 := by
  rw [fanoFactor_eq_survivalProb canonicalTwo logTwo_nonneg check_mean_pos,
    survivalProb_one_logTwo]

/-- 检查 6（平均存活数）：$2e^{-\ln 2}=1$。
    Check 6 (mean surviving count): $2e^{-\ln 2}=1$. -/
theorem check_meanSurvivingCount :
    meanSurvivingCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) = 1 := by
  rw [meanSurvivingCount_eq canonicalTwo logTwo_nonneg, survivalProb_one_logTwo]
  norm_num

/-- 检查 7（非 Poisson）：在该实例中 $\operatorname{Var}[D]\ne\mathbb E[D]$，
    计数统计严格亚 Poisson，而非 Poisson 计数。
    Check 7 (not Poisson): in this instance $\operatorname{Var}[D]\ne\mathbb E[D]$;
    the counting statistics are strictly sub-Poisson, not Poisson counting. -/
theorem check_not_poisson :
    varDecayCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2)
      ≠ meanDecayCount (canonicalMeasure 2 1) (canonicalWaiting 2) (Real.log 2) := by
  rw [check_variance, check_mean]
  norm_num

/-- 检查 8（kernel 衔接）：在一级半衰期 $\ln 2/1$ 处平均存活数为 $2/2=1$。
    Check 8 (kernel bridge): at the first-order half-life $\ln 2/1$ the mean surviving
    count is $2/2=1$. -/
theorem check_halfLife :
    meanSurvivingCount (canonicalMeasure 2 1) (canonicalWaiting 2)
        (ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife 1) = 1 := by
  rw [meanSurvivingCount_at_firstOrderHalfLife canonicalTwo]
  norm_num

/-! ### 假设的必要性：没有独立性时二项公式失效
    Necessity of the independence hypothesis -/

/-- 两个“完全同步”的核素：等待时间都是同一个指数随机变量。每个核素各自都服从
    率为 $1$ 的指数分布。
    Two perfectly correlated nuclei: both waiting times are the same exponential random
    variable. Each nucleus individually has the exponential law with rate $1$. -/
theorem correlated_exp_law (i : Fin 2) :
    HasLaw ((fun _ : Fin 2 => id) i : ℝ → ℝ) (expMeasure 1) (expMeasure 1) :=
  HasLaw.id

/-- 在这个不独立的模型中，衰变计数只可能取 $0$ 或 $2$，因此 $\Pr[D(\ln 2)=1]=0$。
    In this dependent model the decay count only takes the values $0$ or $2$, so
    $\Pr[D(\ln 2)=1]=0$. -/
theorem correlated_decayCount_prob_one :
    (expMeasure 1) {ω : ℝ | decayCount (fun _ : Fin 2 => id) (Real.log 2) ω = 1} = 0 := by
  have he : {ω : ℝ | decayCount (fun _ : Fin 2 => id) (Real.log 2) ω = 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    simp only [decayCount, decayIndicator, Set.mem_ofPred_eq] at hω
    by_cases hc : ω ≤ Real.log 2
    · simp only [id_eq, hc, ite_true] at hω
      norm_num at hω
    · simp only [id_eq, hc, ite_false] at hω
      norm_num at hω
  rw [he, measure_empty]

/-- 独立性假设不可省略：单核素指数律都成立，但 $\Pr[D(\ln 2)=1]=0\ne 1/2$，
    与二项公式给出的值不同。
    The independence hypothesis cannot be dropped: the per-nucleus exponential laws hold,
    but $\Pr[D(\ln 2)=1]=0\ne 1/2$, which differs from the binomial value. -/
theorem independence_not_superfluous :
    (expMeasure 1) {ω : ℝ | decayCount (fun _ : Fin 2 => id) (Real.log 2) ω = 1}
      ≠ ENNReal.ofReal (1 / 2) := by
  rw [correlated_decayCount_prob_one]
  exact fun hc => (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).ne' hc.symm

/-! ### 假设的必要性：衰变常数不同（非“相同”）时二项分布失效
    Necessity of the common decay constant -/

/-- 异质模型：两个相互独立、但衰变常数分别为 $\ln 2$ 与 $\ln 4$（不相同）的核素。
    A heterogeneous model: two mutually independent nuclei whose decay constants are
    $\ln 2$ and $\ln 4$ (not identical). -/
noncomputable def heteroMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi ![expMeasure (Real.log 2), expMeasure (Real.log 4)]

theorem logFour_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

theorem logFour_nonneg : 0 ≤ Real.log 4 := logFour_pos.le

theorem exp_neg_logFour : Real.exp (-Real.log 4) = 1 / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem decayProb_logTwo_one : decayProb (Real.log 2) 1 = 1 / 2 := by
  unfold decayProb survivalProb
  rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem decayProb_logFour_one : decayProb (Real.log 4) 1 = 3 / 4 := by
  unfold decayProb survivalProb
  rw [mul_one, exp_neg_logFour]
  norm_num

/-- 两个核素在时刻 $1$ 的衰变概率参数：$1-e^{-\ln 2}=1/2$。
    The decay-probability parameter of the first nucleus at time $1$:
    $1-e^{-\ln 2}=1/2$. -/
noncomputable def qHalf : I := decayProbI (Real.log 2) logTwo_nonneg zero_le_one

/-- 第二个核素在时刻 $1$ 的衰变概率参数：$1-e^{-\ln 4}=3/4$。
    The decay-probability parameter of the second nucleus at time $1$:
    $1-e^{-\ln 4}=3/4$. -/
noncomputable def qThreeQuarters : I := decayProbI (Real.log 4) logFour_nonneg zero_le_one

theorem coe_qHalf : ((qHalf : I) : ℝ) = 1 / 2 := decayProb_logTwo_one

theorem coe_qThreeQuarters : ((qThreeQuarters : I) : ℝ) = 3 / 4 := decayProb_logFour_one

/-- 异质模型中每个核素各自服从指数分布。
    In the heterogeneous model each nucleus individually has an exponential law. -/
theorem hetero_exp_law (i : Fin 2) :
    HasLaw (canonicalWaiting 2 i) (![expMeasure (Real.log 2), expMeasure (Real.log 4)] i)
      heteroMeasure := by
  have hpi : ∀ j : Fin 2, IsProbabilityMeasure (![expMeasure (Real.log 2), expMeasure (Real.log 4)] j) :=
    Fin.forall_fin_two.2 ⟨isProbabilityMeasure_expMeasure logTwo_pos,
      isProbabilityMeasure_expMeasure logFour_pos⟩
  have h1 : HasLaw (Function.eval i)
      ((Measure.pi ![expMeasure (Real.log 2), expMeasure (Real.log 4)]).map (Function.eval i))
      (Measure.pi ![expMeasure (Real.log 2), expMeasure (Real.log 4)]) :=
    hasLaw_map (measurable_pi_apply i).aemeasurable
  rw [(measurePreserving_eval _ i).map_eq] at h1
  exact h1

/-- 异质模型中两个核素相互独立。
    The two nuclei of the heterogeneous model are mutually independent. -/
theorem hetero_indep :
    iIndepFun (canonicalWaiting 2)
      (Measure.pi ![expMeasure (Real.log 2), expMeasure (Real.log 4)]) := by
  have hpi : ∀ j : Fin 2, IsProbabilityMeasure (![expMeasure (Real.log 2), expMeasure (Real.log 4)] j) :=
    Fin.forall_fin_two.2 ⟨isProbabilityMeasure_expMeasure logTwo_pos,
      isProbabilityMeasure_expMeasure logFour_pos⟩
  exact iIndepFun_pi fun _ => aemeasurable_id

/-- 异质模型中每个衰变指示的 Bernoulli 参数分别为 $1/2$ 与 $3/4$。
    In the heterogeneous model the decay indicators have Bernoulli parameters
    $1/2$ and $3/4$. -/
theorem hetero_indicator_law (i : Fin 2) :
    HasLaw (decayIndicator (canonicalWaiting 2) 1 i) (Ber(1, 0, ![qHalf, qThreeQuarters] i))
      heteroMeasure := by
  fin_cases i
  · exact (expMeasure_indicator_hasLaw logTwo_pos zero_le_one).fun_comp (hetero_exp_law 0)
  · exact (expMeasure_indicator_hasLaw logFour_pos zero_le_one).fun_comp (hetero_exp_law 1)

/-- “相同衰变常数”假设不可省略：两个核素相互独立且各自服从指数分布，
    但衰变常数不同，此时 $D(1)$ 不服从任何二项分布 $\mathrm{Bin}(2,q)$
    （其点概率为 $\Pr[D=1]=1/2$、$\Pr[D=2]=3/8$，与任何 $q$ 的二项分布都不相容）。
    The common-decay-constant hypothesis cannot be dropped: two mutually independent
    nuclei with exponential but different decay constants have a count $D(1)$ that follows no
    binomial distribution $\mathrm{Bin}(2,q)$ (its point probabilities are
    $\Pr[D=1]=1/2$ and $\Pr[D=2]=3/8$, incompatible with a binomial law for any $q$). -/
theorem commonRate_not_superfluous (q : I) :
    ¬ HasLaw (decayCount (canonicalWaiting 2) 1) (Bin(2, q)) heteroMeasure := by
  intro h
  have hmeas : Measurable (fun x : ℝ => if x ≤ 1 then (1 : ℕ) else 0) :=
    Measurable.ite (p := (· ≤ (1 : ℝ))) measurableSet_Iic measurable_const measurable_const
  have hind : iIndepFun (decayIndicator (canonicalWaiting 2) 1) heteroMeasure :=
    hetero_indep.comp (fun _ => fun x : ℝ => if x ≤ 1 then (1 : ℕ) else 0) (fun _ => hmeas)
  have hjoint : HasLaw (fun ω i => decayIndicator (canonicalWaiting 2) 1 i ω)
      (Measure.pi fun i : Fin 2 => Ber(1, 0, ![qHalf, qThreeQuarters] i)) heteroMeasure :=
    iIndepFun.hasLaw_pi hetero_indicator_law hind
  have hS : HasLaw (fun x : Fin 2 → ℕ => ∑ i, x i) (Bin(2, q))
      (Measure.pi fun i : Fin 2 => Ber(1, 0, ![qHalf, qThreeQuarters] i)) :=
    HasLaw.comp_of_hasLaw_comp
      (X := fun ω i => decayIndicator (canonicalWaiting 2) 1 i ω)
      (f := fun x : Fin 2 → ℕ => ∑ i, x i) (Measurable.aemeasurable (by fun_prop))
      hjoint HasLaw.id h
  exact two_bernoulli_sum_not_binomial _ _ q coe_qHalf coe_qThreeQuarters hS

end Checks

end DECAYSTAT
