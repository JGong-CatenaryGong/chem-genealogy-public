/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Root module of the formalization artifact. / 形式化工件的根模块。

  【中文】理论卡陈述：对初始存在的 $N$ 个相互独立且具有相同衰变常数 $\lambda>0$ 的核素，
  每个核素在时刻 $t$ 前的衰变概率为 $p=1-e^{-\lambda t}$。因此衰变计数 $D(t)$ 满足
  $$\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}\qquad(k=0,\ldots,N)。$$
  于是
  $$\mathbb E[D(t)]=N(1-e^{-\lambda t}),\qquad
    \operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t},$$
  当均值为正时 Fano 因子为
  $$\frac{\operatorname{Var}[D(t)]}{\mathbb E[D(t)]}=e^{-\lambda t},$$
  平均存活数为 $Ne^{-\lambda t}$。这些恒等式要求相同且相互独立的生存过程，
  不依赖 Poisson 计数假设或小 $p$ 近似。

  本工件把“衰变常数为 $\lambda$ 的核素”实现为等待时间随机变量 $\tau_i:\Omega\to\mathbb R$，
  其分布是 Mathlib 的指数测度 `ProbabilityTheory.expMeasure lam`；“相互独立”实现为
  Mathlib 的 `iIndepFun`。全部假设放在 `DecayProcess` 的显式字段中
  （`lam_pos`、`prob`、`exp_law`、`indep`）。证明路线：等待时间与可测映射
  $x\mapsto\mathbf 1[x\le t]$ 复合得到相互独立的 Bernoulli 指示变量，其和
  （即 `decayCount`）的分布律为 Mathlib 的 `ProbabilityTheory.binomial`
  （`Proofs.BernoulliSum`），再由此读出点概率、均值、方差与 Fano 因子。
  平均值、方差和分布均直接使用 Mathlib 的 Bochner 积分、`ProbabilityTheory.variance`、
  `HasLaw` 与 `binomial`，不另行重写已有概念。

  Module layout / 模块布局：
  * `Definitions` — `survivalProb`、`decayProb`、`decayProbI`、模型结构 `DecayProcess`、
    观测量 `decayIndicator`、`decayCount`、`survivingCount`、`meanDecayCount`、
    `varDecayCount`、`meanSurvivingCount`、`fanoFactor`，以及典型模型
    `canonicalWaiting`、`canonicalMeasure`；
  * `Proofs.BernoulliSum` — 典范样本空间上独立 Bernoulli 之和的前推移等于 `Bin(N, p)`；
  * `Proofs.Moments` — Bernoulli 与二项分布的方差；
  * `Proofs.Decay` — Theory Card 的主结论与推论；
  * `Proofs.Checks` — 典型模型实例、数值检查（$N=2$、$\lambda=1$、$t=\ln 2$）与
    独立性、相同衰变常数假设的必要性；
  * `Proofs` — 证明模块汇总；
  * `Statements` — 公开陈述层：主定理与卡片各条陈述的对应接口。

  Scope notes / 范围说明：
  * 只对 $t\ge 0$（流逝时间非负）陈述结论；
  * 只形式化卡片声明的“相同且相互独立的指数生存过程”模型类，不涉及 Poisson 近似、
    小 $p$ 极限、分支衰变链或非指数（非 Markov）衰变；
  * 衰变常数 $\lambda$ 的含义（存活函数 $e^{-\lambda t}$）、“相互独立”的含义
    （等待时间族的联合独立）、等待时间随机变量的正则性（几乎处处可测）与概率空间
    底层假设记录在 report 的 `premise_gaps` 中。

  【English】Theory Card statement: for $N$ initially present, mutually independent nuclei
  with common decay constant $\lambda>0$, each nucleus has decay probability
  $p=1-e^{-\lambda t}$ by time $t$. The decay count $D(t)$ therefore satisfies
  $$\Pr[D(t)=k]=\binom{N}{k}p^k(1-p)^{N-k}\qquad(k=0,\ldots,N).$$
  Hence
  $$\mathbb E[D(t)]=N(1-e^{-\lambda t}),\qquad
    \operatorname{Var}[D(t)]=N(1-e^{-\lambda t})e^{-\lambda t},$$
  the Fano factor is
  $$\frac{\operatorname{Var}[D(t)]}{\mathbb E[D(t)]}=e^{-\lambda t}$$
  whenever the mean is positive, and the mean surviving count is $Ne^{-\lambda t}$.
  These identities require identical independent survival processes and do not assume
  Poisson counting or a small-$p$ approximation.

  The artifact models "a nucleus with decay constant $\lambda$" by a waiting-time random
  variable $\tau_i:\Omega\to\mathbb R$ whose law is Mathlib's exponential measure
  `ProbabilityTheory.expMeasure lam`, and "mutually independent" by Mathlib's `iIndepFun`.
  All hypotheses are explicit fields of `DecayProcess`
  (`lam_pos`, `prob`, `exp_law`, `indep`). Proof route: composing the waiting times with the
  measurable map $x\mapsto\mathbf 1[x\le t]$ gives mutually independent Bernoulli indicators
  whose sum (`decayCount`) has Mathlib's binomial law `ProbabilityTheory.binomial`
  (`Proofs.BernoulliSum`); point probabilities, mean, variance, and Fano factor are then read
  off. Means, variances, and laws use Mathlib's Bochner integral,
  `ProbabilityTheory.variance`, `HasLaw`, and `binomial` directly; no existing concept is
  redefined.

  * `Definitions` — `survivalProb`, `decayProb`, `decayProbI`, the model structure
    `DecayProcess`, the observables `decayIndicator`, `decayCount`, `survivingCount`,
    `meanDecayCount`, `varDecayCount`, `meanSurvivingCount`, `fanoFactor`, and the
    canonical model `canonicalWaiting`, `canonicalMeasure`;
  * `Proofs.BernoulliSum` — the pushforward of the product Bernoulli measure under the
    coordinate sum equals `Bin(N, p)`;
  * `Proofs.Moments` — variances of the Bernoulli and binomial laws;
  * `Proofs.Decay` — the Theory Card's main conclusions and corollaries;
  * `Proofs.Checks` — the canonical instance, numerical checks ($N=2$, $\lambda=1$,
    $t=\ln 2$), and the necessity of independence and the common decay constant;
  * `Proofs` — aggregator of the proof modules;
  * `Statements` — public statement layer: the main theorems, clause by clause.

  Scope notes:
  * conclusions are stated for $t\ge 0$ (nonnegative elapsed time);
  * only the card's model class of "identical, mutually independent exponential survival
    processes" is formalized; no Poisson approximation, small-$p$ limit, decay chains, or
    non-exponential (non-Markovian) decay;
  * the meaning of the decay constant $\lambda$ (survival function $e^{-\lambda t}$), the
    meaning of "mutually independent" (joint independence of the waiting-time family), the
    regularity of the waiting-time random variables (almost-everywhere measurability), and
    the underlying probability space are recorded in the report's `premise_gaps`.
-/
import Statements
