import Proofs.Derivation
import Proofs.Properties
import Proofs.Integration
import Proofs.Checks

/-!
  Theory TH-000116 — van't Hoff Temperature Dependence of Equilibrium Constants
  (平衡常数的 van't Hoff 温度依赖)
  Proofs module / 证明模块汇总.

  【中文】本模块汇总四个证明子模块：
  * `Proofs.Derivation` — van't Hoff 微分形式与移位对数 $\ln K^\circ(T)+(h/R)T^{-1}$ 的导数；
  * `Proofs.Properties` — $\Delta_rH^\circ$ 的符号决定 $K^\circ$ 随 $T$ 增大或减小；
  * `Proofs.Integration` — 两温度积分形式、其逆命题以及反应焓随温度变化时的不精确性；
  * `Proofs.Checks` — 两个具体模型与非空性 / 非平凡性检验。

  [English] This module aggregates the four proof submodules:
  * `Proofs.Derivation` — the van't Hoff differential form and the derivative of the shifted
    logarithm $\ln K^\circ(T)+(h/R)T^{-1}$;
  * `Proofs.Properties` — the sign of $\Delta_rH^\circ$ decides whether $K^\circ$ increases or
    decreases with $T$;
  * `Proofs.Integration` — the two-temperature integrated form, its converse, and its inexactness
    when the reaction enthalpy depends on temperature;
  * `Proofs.Checks` — two concrete models and the non-vacuity / nontriviality checks.
-/
