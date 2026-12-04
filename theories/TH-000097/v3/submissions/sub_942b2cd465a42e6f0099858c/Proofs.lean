import Proofs.Moments
import Proofs.Ordering
import Proofs.Checks

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs module / 证明模块汇总.

  【中文】本模块汇总三个证明子模块：
  * `Proofs.Moments` — 两个反常积分矩 $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$、
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$ 以及 $\tau_I$ 的闭式；
  * `Proofs.Ordering` — 加权 Cauchy–Schwarz 不等式、方差恒等式、$\tau_A\le\tau_I$
    与等号成立的充要条件；
  * `Proofs.Checks` — 双组分 / 单组分具体模型与非空性、非平凡性检验。

  [English] This module aggregates the three proof submodules:
  * `Proofs.Moments` — the two improper-integral moments
    $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$ and
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$, and the closed form of $\tau_I$;
  * `Proofs.Ordering` — the weighted Cauchy–Schwarz inequality, the variance identity,
    $\tau_A\le\tau_I$ and the iff characterization of equality;
  * `Proofs.Checks` — concrete two-component / single-component models and the non-vacuity /
    nontriviality checks.
-/
