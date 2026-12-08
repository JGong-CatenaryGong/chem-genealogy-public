/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Statements.lean — 理论卡陈述的公开定理接口 / Public theorem interface for the card.

  【中文】本模块面向关系分析与人阅读，逐条对应 Theory Card 的陈述：
  1. 每个核素在时刻 $t$ 前的衰变概率为 $1-e^{-\lambda t}$
     （`card_decayProbability`，存活概率形式 `card_survivalProbability`）；
  2. 主结论：衰变计数 $D(t)$ 服从二项分布，
     $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$（$k=0,\ldots,N$，$p=1-e^{-\lambda t}$）
     （`card_decayCount_distribution`；分布律形式 `card_decayCount_hasLaw_binomial`）；
  3. $\mathbb E[D(t)]=N(1-e^{-\lambda t})$（`card_mean`）；
  4. $\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$（`card_variance`）；
  5. 均值为正时 Fano 因子为 $e^{-\lambda t}$（`card_fanoFactor`）；
  6. 平均存活数为 $Ne^{-\lambda t}$（`card_meanSurvivingCount`）。
  另给出卡片描述句（Fano 因子随存活概率下降而从 $1$ 趋于 $0$）的形式化
  `card_fanoFactor_description`，以及“计数不是 Poisson 计数”的 `card_not_poisson`。
  所有结论都只在 `DecayProcess` 的显式假设下成立：$\lambda>0$、概率空间、
  每个核素等待时间服从率为 $\lambda$ 的指数分布、核素相互独立。

  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. each nucleus has decay probability $1-e^{-\lambda t}$ by time $t$
     (`card_decayProbability`; survival form `card_survivalProbability`);
  2. main conclusion: the decay count $D(t)$ has the binomial distribution
     $\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}$ for $k=0,\ldots,N$ with $p=1-e^{-\lambda t}$
     (`card_decayCount_distribution`; law form `card_decayCount_hasLaw_binomial`);
  3. $\mathbb E[D(t)]=N(1-e^{-\lambda t})$ (`card_mean`);
  4. $\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$ (`card_variance`);
  5. whenever the mean is positive, the Fano factor equals $e^{-\lambda t}$
     (`card_fanoFactor`);
  6. the mean surviving count is $Ne^{-\lambda t}$ (`card_meanSurvivingCount`).
  It also formalizes the card's descriptive sentence (the Fano factor decreases from $1$
  toward $0$ as the survival probability decreases) as `card_fanoFactor_description`, and
  `card_not_poisson` stating that the counting is not Poisson counting.
  All conclusions hold only under the explicit hypotheses of `DecayProcess`: $\lambda>0$,
  a probability space, exponential waiting times with common rate $\lambda$, and mutually
  independent nuclei.
-/
import Proofs

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open scoped Topology
open MeasureTheory Measure Set Filter ProbabilityTheory

namespace DECAYSTAT

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ} {P : Measure Ω} {τ : Fin N → Ω → ℝ}

/-- 公开陈述 1：每个核素在时刻 `t` 前的衰变概率为 $1-e^{-\lambda t}$。
    Public statement 1: each nucleus has decay probability $1-e^{-\lambda t}$ by time `t`. -/
theorem card_decayProbability (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    P {ω | τ i ω ≤ t} = ENNReal.ofReal (decayProb lam t) :=
  nucleus_decayProb h ht i

/-- 公开陈述 1'：每个核素的存活概率为 $e^{-\lambda t}$。
    Public statement 1': the per-nucleus survival probability is $e^{-\lambda t}$. -/
theorem card_survivalProbability (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    P {ω | t < τ i ω} = ENNReal.ofReal (survivalProb lam t) :=
  nucleus_survivalProb h ht i

/-- 公开陈述 2（主结论）：对 $k=0,\ldots,N$（以 `Fin (N+1)` 为下标），
    $\Pr[D(t)=k]=\binom{N}{k}(1-e^{-\lambda t})^k(e^{-\lambda t})^{N-k}$。
    Public statement 2 (main conclusion): for $k=0,\ldots,N$ (indexed by `Fin (N+1)`),
    $\Pr[D(t)=k]=\binom{N}{k}(1-e^{-\lambda t})^k(e^{-\lambda t})^{N-k}$. -/
theorem card_decayCount_distribution (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin (N + 1)) :
    P {ω | decayCount τ t ω = (k : ℕ)}
      = ENNReal.ofReal ((N.choose (k : ℕ) : ℝ) * decayProb lam t ^ (k : ℕ)
          * survivalProb lam t ^ (N - (k : ℕ))) :=
  decayCount_prob h ht k

/-- 公开陈述 2'：衰变计数的分布律为 `Bin(N, p)`，$p=1-e^{-\lambda t}$
    （Mathlib `HasLaw` 形式）。
    Public statement 2': the law of the decay count is `Bin(N, p)` with
    $p=1-e^{-\lambda t}$ (Mathlib's `HasLaw` form). -/
theorem card_decayCount_hasLaw_binomial (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (decayCount τ t) (Bin(N, decayProbI lam h.lam_pos.le ht)) P :=
  decayCount_hasLaw_binomial h ht

/-- 公开陈述 3：$\mathbb E[D(t)]=N(1-e^{-\lambda t})$。
    Public statement 3: $\mathbb E[D(t)]=N(1-e^{-\lambda t})$. -/
theorem card_mean (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    meanDecayCount P τ t = N * decayProb lam t :=
  meanDecayCount_eq h ht

/-- 公开陈述 4：$\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$。
    Public statement 4: $\operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t}$. -/
theorem card_variance (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    varDecayCount P τ t = N * decayProb lam t * survivalProb lam t :=
  varDecayCount_eq h ht

/-- 公开陈述 5：当均值为正时 Fano 因子为 $e^{-\lambda t}$。
    Public statement 5: whenever the mean is positive, the Fano factor is $e^{-\lambda t}$. -/
theorem card_fanoFactor (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t)
    (hmean : 0 < meanDecayCount P τ t) :
    fanoFactor P τ t = survivalProb lam t :=
  fanoFactor_eq_survivalProb h ht hmean

/-- 公开陈述 6：平均存活数为 $Ne^{-\lambda t}$。
    Public statement 6: the mean surviving count is $Ne^{-\lambda t}$. -/
theorem card_meanSurvivingCount (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 ≤ t) :
    meanSurvivingCount P τ t = N * survivalProb lam t :=
  meanSurvivingCount_eq h ht

/-- 公开陈述 7（卡片描述句）：当 $N\ge 1$ 时，Fano 因子在 $(0,\infty)$ 上随时间单调不增，
    在 $t\to 0^+$ 处趋于 $1$，在 $t\to\infty$ 时趋于 $0$（即随存活概率下降而从 $1$ 趋于 $0$）。
    Public statement 7 (card description): for $N\ge 1$, the Fano factor is nonincreasing in
    time on $(0,\infty)$, tends to $1$ as $t\to 0^+$, and tends to $0$ as $t\to\infty$
    (it decreases from $1$ toward $0$ as the survival probability decreases). -/
theorem card_fanoFactor_description (h : DecayProcess lam P τ) (hN : 0 < N) :
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → fanoFactor P τ t₂ ≤ fanoFactor P τ t₁)
      ∧ Tendsto (fanoFactor P τ) (𝓝[>] 0) (𝓝 1)
      ∧ Tendsto (fanoFactor P τ) atTop (𝓝 0) := by
  refine ⟨fun t₁ t₂ ht₁ ht₂ => fanoFactor_antitone h ht₁.le ht₂
    (meanDecayCount_pos_of_pos h ht₁ hN) (meanDecayCount_pos_of_pos h (lt_of_lt_of_le ht₁ ht₂) hN),
    fanoFactor_tendsto_nhdsWithin_zero_one h hN, fanoFactor_tendsto_atTop_zero h hN⟩

/-- 公开陈述 8（卡片声明“不依赖 Poisson 计数”）：$t>0$ 且均值为正时，
    方差严格小于均值，计数统计是亚 Poisson 的而非 Poisson 的。
    Public statement 8 (the card does not assume Poisson counting): for $t>0$ with
    positive mean, the variance is strictly smaller than the mean, so the counting statistics
    are sub-Poisson rather than Poisson. -/
theorem card_not_poisson (h : DecayProcess lam P τ) {t : ℝ} (ht : 0 < t)
    (hmean : 0 < meanDecayCount P τ t) :
    varDecayCount P τ t < meanDecayCount P τ t :=
  varDecayCount_lt_meanDecayCount h ht hmean

end DECAYSTAT
