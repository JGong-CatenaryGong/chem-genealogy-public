/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs.lean — 证明模块汇总 / aggregator of the proof modules

  【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
  * `Proofs.Attenuation`：积分因子与中值定理——衰减定律的指数解、正性、两点的对数之比；
  * `Proofs.Absorbance`：十进制吸光度与透射比的代数、沿光程的积分（微积分基本定理）、
    kernel 接口 `interface` 的投影；
  * `Proofs.Mixtures`：有限乘积的求导法则、透射比相乘的混合光束、吸光度加和性、沿光程的可加性；
  * `Proofs.Limits`：吸光系数随浓度变化的示例；
  * `Proofs.Checks`：非空性与非平凡性检查。

  [English] This module aggregates the proof modules for the statement layer `Statements.lean`:
  * `Proofs.Attenuation`: integrating factor and mean value theorem, the exponential solution of
    the attenuation law, positivity, logarithmic ratios between two points;
  * `Proofs.Absorbance`: algebra of the decadic absorbance and transmittance, integration along
    the path (fundamental theorem of calculus), projections of the kernel interface `interface`;
  * `Proofs.Mixtures`: product rule for finite products, the mixture beam from multiplying
    transmittances, absorbance additivity, additivity along the path;
  * `Proofs.Limits`: the example of a concentration-dependent absorptivity;
  * `Proofs.Checks`: non-emptiness and non-triviality checks.
-/
import Proofs.Attenuation
import Proofs.Absorbance
import Proofs.Mixtures
import Proofs.Limits
import Proofs.Checks
