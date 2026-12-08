/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Proofs.lean — 证明模块汇总 / Aggregator of the proof modules.

  【中文】本模块按依赖顺序汇总证明模块，供 `Statements.lean` 陈述层引用：
  * `Proofs.BernoulliSum`：典范样本空间上独立 Bernoulli 之和的前推移等于 `Bin(N, p)`；
  * `Proofs.Moments`：单个 Bernoulli 变量的方差与二项分布的方差 $Np(1-p)$；
  * `Proofs.Decay`：Theory Card 的主结论（单核衰变概率、二项分布、均值、方差、
    Fano 因子、平均存活数）及其推论（均值恒正的刻画、亚 Poisson 性质、
    Fano 因子的单调性与极限、与 kernel 一级半衰期的衔接）；
  * `Proofs.Checks`：典型模型实例、数值检查与独立性、相同衰变常数假设的必要性。
  [English] This module aggregates the proof modules in dependency order for the
  statement layer `Statements.lean`:
  * `Proofs.BernoulliSum`: the pushforward of the product Bernoulli measure under the
    coordinate sum equals `Bin(N, p)`;
  * `Proofs.Moments`: the variance of a single Bernoulli variable and of the binomial
    distribution, $Np(1-p)$;
  * `Proofs.Decay`: the Theory Card's main conclusions (per-nucleus decay probability,
    binomial law, mean, variance, Fano factor, mean surviving count) together with
    corollaries (characterization of a positive mean, the sub-Poisson property, monotonicity
    and limits of the Fano factor, and a bridge to the kernel's first-order half-life);
  * `Proofs.Checks`: the canonical instance, numerical checks, and the necessity of
    independence and the common decay constant.
-/
import Proofs.BernoulliSum
import Proofs.Moments
import Proofs.Decay
import Proofs.Checks
