/-
  TH-000168 — Grand Canonical Ensemble and Particle-Number Fluctuations (GRAND)

  Root module.

  The theory card describes an open system in equilibrium with an energy and a
  particle reservoir, at fixed temperature `T`, volume `V` and chemical
  potential `μ`.  With `β = (k_B T)⁻¹` and fugacity `z = exp(β μ)`, the grand
  partition function is

      Ξ(z, V, T) = Σ_{N=0}^{∞} z^N Z_N(V, T),

  where `Z_N` is the canonical partition function of the `N`-particle system.
  The ensemble generates the pressure through `p V = k_B T ln Ξ`, the mean
  particle number through `⟨N⟩ = z ∂_z ln Ξ`, and the particle-number
  fluctuations through `Var(N) = (z ∂_z)² ln Ξ`.  For a classical monatomic
  ideal gas with thermal wavelength `λ_T = h / sqrt(2 π m k_B T)` the canonical
  weights are `Z_N = (V / λ_T³)^N / N !`, so that `Ξ = exp(z V / λ_T³)` and
  `⟨N⟩ / V = z / λ_T³` whenever the series converges.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the notation: `beta C T = 1/(k_B T)` and
    `fugacity C T μ = exp(β μ)` from the shared kernel structure
    `ChemLean.Kernel.PhysicalConstants`; `GrandEnsemble` bundles the canonical
    weights `Z_N ≥ 0` with `Z_0 > 0`; `grandPartition` is `Ξ`; `numberSum`
    and `numberSquareSum` are the first and second moment series;
    `fugacityDeriv` and `fugacitySecondDeriv` are the term-by-term derivative
    series; `meanNumber`, `secondMoment` and `numberVariance` are the ensemble
    averages; `pressure` is `k_B T ln Ξ / V`; `thermalWavelength` is `λ_T`;
    `idealCanonical` and `idealGas` are the ideal gas weights `(V/λ³)^N/N!`.
  * `Proofs.lean` proves the analysis: inside the radius of convergence the
    grand series and its moment series are termwise differentiable
    (`hasDerivAt_grandPartition_of_summable`,
    `hasDerivAt_numberSum_of_summable`), whence
    `meanNumber_eq_fugacity_deriv_log` and
    `numberVariance_eq_second_fugacity_deriv`, collected in
    `grand_canonical_identities`; the ideal gas closed forms
    (`grandPartition_idealGas`, `meanNumber_idealGas`,
    `numberVariance_idealGas`) and the derived relations
    `idealGas_density`, `idealGas_pressure_mul_volume` and
    `idealGas_density_thermalWavelength`.
  * `Statements.lean` states the card-level capstones:
    `grand_canonical_pressure`, `grand_canonical_mean`,
    `grand_canonical_variance`, `ideal_gas_partitionFunction`,
    `ideal_gas_density`, `ideal_gas_law`,
    `ideal_gas_variance_eq_mean` and `ideal_gas_density_thermal`.
  * `Theory.lean` (this file) imports the modules as the entry point.

  The one analytic hypothesis that the card leaves implicit is recorded in
  `report.json.premise_gaps`: the identities are proved under the assumption
  that the second moment series `Σ_N N² z'^N Z_N` converges at some fugacity
  `z' > z` (i.e. that `z` lies strictly inside the radius of convergence), so
  that the grand series may be differentiated term by term.

  理论卡编号 TH-000168 —— Grand Canonical 系综与粒子数涨落（GRAND），
  根模块。

  理论卡描述与能量库和粒子库达到平衡的开放体系，温度 `T`、体积 `V` 与化学势
  `μ` 固定。取 `β = (k_B T)⁻¹` 与逸度 `z = exp(β μ)`，巨配分函数为

      Ξ(z, V, T) = Σ_{N=0}^{∞} z^N Z_N(V, T)，

  其中 `Z_N` 是 `N` 粒子体系的正则配分函数。该系综通过
  `p V = k_B T ln Ξ` 给出压强，通过 `⟨N⟩ = z ∂_z ln Ξ` 给出平均粒子数，
  通过 `Var(N) = (z ∂_z)² ln Ξ` 给出粒子数涨落。对热波长为
  `λ_T = h / sqrt(2 π m k_B T)` 的经典单原子理想气体，正则权重为
  `Z_N = (V / λ_T³)^N / N !`，于是在级数收敛时 `Ξ = exp(z V / λ_T³)` 且
  `⟨N⟩ / V = z / λ_T³`。

  工件组织如下。

  * `Definitions.lean` 固定记号：由共享 kernel 结构
    `ChemLean.Kernel.PhysicalConstants` 定义 `beta C T = 1/(k_B T)` 与
    `fugacity C T μ = exp(β μ)`；`GrandEnsemble` 打包正则权重 `Z_N ≥ 0` 与
    `Z_0 > 0`；`grandPartition` 是 `Ξ`；`numberSum` 与 `numberSquareSum` 是
    一阶与二阶矩级数；`fugacityDeriv` 与 `fugacitySecondDeriv` 是逐项求导
    级数；`meanNumber`、`secondMoment` 与 `numberVariance` 是系综平均；
    `pressure` 是 `k_B T ln Ξ / V`；`thermalWavelength` 是 `λ_T`；
    `idealCanonical` 与 `idealGas` 是理想气体权重 `(V/λ³)^N/N!`。
  * `Proofs.lean` 证明分析内容：在收敛半径内巨级数及其矩级数可逐项求导
    （`hasDerivAt_grandPartition_of_summable`、
    `hasDerivAt_numberSum_of_summable`），由此得到
    `meanNumber_eq_fugacity_deriv_log` 与
    `numberVariance_eq_second_fugacity_deriv`，并汇总为
    `grand_canonical_identities`；理想气体的闭式
    （`grandPartition_idealGas`、`meanNumber_idealGas`、
    `numberVariance_idealGas`）以及导出的关系
    `idealGas_density`、`idealGas_pressure_mul_volume` 与
    `idealGas_density_thermalWavelength`。
  * `Statements.lean` 陈述卡片级收尾定理：`grand_canonical_pressure`、
    `grand_canonical_mean`、`grand_canonical_variance`、
    `ideal_gas_partitionFunction`、`ideal_gas_density`、`ideal_gas_law`、
    `ideal_gas_variance_eq_mean` 与 `ideal_gas_density_thermal`。
  * `Theory.lean`（本文件）作为入口导入各模块。

  理论卡未显式写出的唯一分析前提记录在 `report.json.premise_gaps` 中：
  诸恒等式在“二阶矩级数 `Σ_N N² z'^N Z_N` 在某个逸度 `z' > z` 处收敛”
  （即 `z` 严格位于收敛半径内）的假设下证明，从而巨级数可以逐项求导。
-/
import Definitions
import Proofs
import Statements
