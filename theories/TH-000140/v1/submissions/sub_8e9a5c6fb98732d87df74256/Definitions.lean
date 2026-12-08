/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Definitions.lean — 单核素存活/衰变概率、独立指数衰变模型与衰变计数观测量。
  Survival and decay probabilities of one nucleus, the independent exponential-decay model,
  and the decay-count observables.

  【中文】理论卡陈述：初始存在 $N$ 个相互独立、具有相同衰变常数 $\lambda>0$ 的核素，
  每个核素在时刻 $t$ 前的衰变概率为 $p=1-e^{-\lambda t}$；于是衰变计数 $D(t)$ 服从二项分布
  $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$，均值为 $N(1-e^{-\lambda t})$，
  方差为 $N(1-e^{-\lambda t})e^{-\lambda t}$，Fano 因子（均值为正时）为 $e^{-\lambda t}$，
  平均存活数为 $Ne^{-\lambda t}$。

  本工件把“衰变常数为 $\lambda$ 的核素”实现为等待时间随机变量 $\tau_i:\Omega\to\mathbb R$，
  其分布是 Mathlib 的指数测度 `ProbabilityTheory.expMeasure lam`（即存活函数为 $e^{-\lambda t}$）；
  “相互独立”实现为 Mathlib 的 `iIndepFun`。全部假设放在 `DecayProcess` 的显式字段中。
  单核素存活概率 `survivalProb lam t = exp (-(lam * t))`、衰变概率
  `decayProb lam t = 1 - survivalProb lam t`；衰变指示 `decayIndicator`、衰变计数
  `decayCount`、存活计数 `survivingCount`，以及均值 `meanDecayCount`、方差
  `varDecayCount` 与 Fano 因子 `fanoFactor` 均直接建立在 Mathlib 的 Bochner 积分与
  `ProbabilityTheory.variance` 之上，不另行重写 Mathlib 已有的概念。

  【English】Theory Card statement: for $N$ initially present, mutually independent nuclei
  with common decay constant $\lambda>0$, each nucleus has decay probability
  $p=1-e^{-\lambda t}$ by time $t$; the decay count $D(t)$ therefore has distribution
  $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$, mean $N(1-e^{-\lambda t})$,
  variance $N(1-e^{-\lambda t})e^{-\lambda t}$, Fano factor $e^{-\lambda t}$
  (whenever the mean is positive), and mean surviving count $Ne^{-\lambda t}$.

  The artifact models "a nucleus with decay constant $\lambda$" by a waiting-time random
  variable $\tau_i:\Omega\to\mathbb R$ whose law is Mathlib's exponential measure
  `ProbabilityTheory.expMeasure lam` (survival function $e^{-\lambda t}$), and
  "mutually independent" by Mathlib's `iIndepFun`. All hypotheses are explicit fields of
  `DecayProcess`. The per-nucleus survival probability `survivalProb lam t = exp (-(lam * t))`
  and decay probability `decayProb lam t = 1 - survivalProb lam t`, the decay indicator
  `decayIndicator`, the decay count `decayCount`, the surviving count `survivingCount`, and
  the mean `meanDecayCount`, variance `varDecayCount`, and Fano factor `fanoFactor` are built
  directly on Mathlib's Bochner integral and `ProbabilityTheory.variance`; no existing
  Mathlib concept is redefined.
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open MeasureTheory Measure Set ProbabilityTheory

namespace DECAYSTAT

/-! ### 单核素的存活概率与衰变概率
    Survival and decay probabilities of one nucleus -/

/-- 单核素存活概率：衰变常数为 `lam` 的核素在时刻 `t` 仍未衰变的概率 $e^{-\lambda t}$。
    Survival probability of one nucleus with decay constant `lam` up to time `t`:
    $e^{-\lambda t}$. -/
noncomputable def survivalProb (lam t : ℝ) : ℝ := Real.exp (-(lam * t))

/-- 单核素衰变概率：在时刻 `t` 前已衰变的概率 $1-e^{-\lambda t}$。
    Decay probability of one nucleus by time `t`: $1-e^{-\lambda t}$. -/
noncomputable def decayProb (lam t : ℝ) : ℝ := 1 - survivalProb lam t

/-- $1-$`decayProb` $=$ `survivalProb`。 -/
theorem one_sub_decayProb (lam t : ℝ) : 1 - decayProb lam t = survivalProb lam t := by
  simp [decayProb, sub_sub_cancel]

theorem survivalProb_pos (lam t : ℝ) : 0 < survivalProb lam t := Real.exp_pos _

theorem survivalProb_nonneg (lam t : ℝ) : 0 ≤ survivalProb lam t := (survivalProb_pos lam t).le

theorem survivalProb_le_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    survivalProb lam t ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam ht))

theorem decayProb_nonneg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) : 0 ≤ decayProb lam t := by
  unfold decayProb survivalProb
  exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam ht)))

theorem decayProb_le_one (lam t : ℝ) : decayProb lam t ≤ 1 := by
  unfold decayProb survivalProb
  exact sub_le_self _ (Real.exp_pos _).le

/-- 衰变概率作为单位区间 $I=[0,1]$ 中的元素（Mathlib 二项/Bernoulli 分布的参数类型）。
    The decay probability as an element of the unit interval $I=[0,1]$
    (the parameter type of Mathlib's binomial and Bernoulli distributions). -/
noncomputable def decayProbI (lam : ℝ) {t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) : I :=
  ⟨decayProb lam t, decayProb_nonneg hlam ht, decayProb_le_one lam t⟩

/-- 单位区间元素的实数值就是 `decayProb`。
    The real value of the unit-interval element is `decayProb`. -/
theorem coe_decayProbI (lam : ℝ) {t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ((decayProbI lam hlam ht : I) : ℝ) = decayProb lam t := rfl

/-- 衰变常数 $\lambda$ 的单位约定（复用共享 kernel 的 `QuantityConvention`）。
    Unit convention of the decay constant $\lambda$
    (reusing the shared kernel's `QuantityConvention`). -/
def decayConstantConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "λ", unit := "s⁻¹", reference := "exponential decay N(t) = N₀ e^{-λt}" }

/-! ### 独立指数衰变模型
    The independent exponential-decay model -/

/-- 独立指数衰变模型（Theory Card 的假设，全部为显式字段）：
    在概率空间 $(\Omega,\mathbb P)$ 上有 $N$ 个核素的等待时间 $\tau_i:\Omega\to\mathbb R$，
    满足 $\lambda>0$，$\mathbb P$ 是概率测度，每个 $\tau_i$ 服从率为 $\lambda$ 的指数分布
    （`HasLaw (τ i) (expMeasure lam) P`），且 $(\tau_i)$ 相互独立（`iIndepFun τ P`）。

    The independent exponential-decay model (the Theory Card's hypotheses as explicit
    fields): on a probability space $(\Omega,\mathbb P)$, waiting times
    $\tau_i:\Omega\to\mathbb R$ of $N$ nuclei satisfy $\lambda>0$, $\mathbb P$ is a
    probability measure, each $\tau_i$ has the exponential law with rate $\lambda$
    (`HasLaw (τ i) (expMeasure lam) P`), and the family $(\tau_i)$ is mutually independent
    (`iIndepFun τ P`). -/
structure DecayProcess {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (P : Measure Ω)
    (τ : Fin N → Ω → ℝ) : Prop where
  /-- 衰变常数严格为正：$\lambda>0$。
      The decay constant is strictly positive: $\lambda>0$. -/
  lam_pos : 0 < lam
  /-- 底层样本空间是概率空间：$\mathbb P(\Omega)=1$。
      The underlying sample space carries a probability measure: $\mathbb P(\Omega)=1$. -/
  prob : IsProbabilityMeasure P
  /-- 每个核素的等待时间服从率为 `lam` 的指数分布（共同衰变常数）。
      Each nucleus has an exponentially distributed waiting time with rate `lam`
      (common decay constant). -/
  exp_law : ∀ i, HasLaw (τ i) (expMeasure lam) P
  /-- 核素相互独立：等待时间族相互独立。
      The nuclei are mutually independent: the waiting-time family is independent. -/
  indep : iIndepFun τ P

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ### 衰变计数观测量
    Decay-count observables -/

/-- 衰变指示：核素 `i` 在时刻 `t` 前已衰变则为 `1`，否则为 `0`。
    Decay indicator: `1` if nucleus `i` has decayed by time `t`, else `0`. -/
noncomputable def decayIndicator (τ : Fin N → Ω → ℝ) (t : ℝ) (i : Fin N) : Ω → ℕ :=
  fun ω => if τ i ω ≤ t then 1 else 0

/-- 衰变计数 $D(t)$：到时刻 `t` 为止已衰变的核素个数。
    The decay count $D(t)$: the number of nuclei that have decayed by time `t`. -/
noncomputable def decayCount (τ : Fin N → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  ∑ i, decayIndicator τ t i ω

/-- 存活计数：时刻 `t` 仍然存在的核素个数 $N-D(t)$。
    Surviving count: the number of nuclei still present at time `t`, $N-D(t)$. -/
noncomputable def survivingCount (τ : Fin N → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  N - decayCount τ t ω

/-- 平均衰变计数 $\mathbb E[D(t)]$（Bochner 积分）。
    Mean decay count $\mathbb E[D(t)]$ (Bochner integral). -/
noncomputable def meanDecayCount (P : Measure Ω) (τ : Fin N → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (decayCount τ t ω : ℝ) ∂P

/-- 衰变计数的方差 $\operatorname{Var}[D(t)]$（Mathlib 的 `ProbabilityTheory.variance`）。
    Variance of the decay count $\operatorname{Var}[D(t)]$
    (Mathlib's `ProbabilityTheory.variance`). -/
noncomputable def varDecayCount (P : Measure Ω) (τ : Fin N → Ω → ℝ) (t : ℝ) : ℝ :=
  Var[fun ω => (decayCount τ t ω : ℝ); P]

/-- 平均存活计数 $\mathbb E[N-D(t)]$。
    Mean surviving count $\mathbb E[N-D(t)]$. -/
noncomputable def meanSurvivingCount (P : Measure Ω) (τ : Fin N → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (survivingCount τ t ω : ℝ) ∂P

/-- Fano 因子：方差与均值之比 $\operatorname{Var}[D(t)]/\mathbb E[D(t)]$。
    The Fano factor: variance over mean,
    $\operatorname{Var}[D(t)]/\mathbb E[D(t)]$. -/
noncomputable def fanoFactor (P : Measure Ω) (τ : Fin N → Ω → ℝ) (t : ℝ) : ℝ :=
  varDecayCount P τ t / meanDecayCount P τ t

/-! ### 典型模型
    The canonical model -/

/-- 典型模型：乘积概率空间 $(\mathbb R^N,\bigotimes_i\text{expMeasure}(\lambda))$ 上的
    $N$ 个坐标投影，即 $N$ 个相互独立的指数等待时间。
    Canonical model: the $N$ coordinate projections on the product probability space
    $(\mathbb R^N,\bigotimes_i\text{expMeasure}(\lambda))$, i.e. $N$ mutually independent
    exponential waiting times. -/
def canonicalWaiting (N : ℕ) : Fin N → (Fin N → ℝ) → ℝ := fun i ω => ω i

/-- 典型模型的乘积概率测度。
    The product probability measure of the canonical model. -/
noncomputable def canonicalMeasure (N : ℕ) (lam : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => expMeasure lam

end DECAYSTAT
