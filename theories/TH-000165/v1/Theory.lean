/-
  TH-000165 — Arrhenius Temperature Dependence of Rate Constants
  Root module (entry point).

  The theory card states: for a reaction following the Arrhenius model the rate
  constant is `k = A exp(-Ea/(RT))`, with frequency factor `A`, molar activation
  energy `Ea ≥ 0`, gas constant `R` and absolute temperature `T > 0`.  Taking
  logarithms gives `ln k = ln A - (Ea/R)(1/T)`, so a plot of `ln k` against
  `1/T` is a line with slope `-Ea/R` and intercept `ln A`.  For two temperatures
  `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`, which can be inverted to extract `Ea`.
  The card explicitly restricts these identities to a single effective kinetic
  channel with `A` and `Ea` constant over the fitting interval; parallel
  mechanisms, tunnelling and strongly temperature-dependent prefactors are
  outside the model.

  Organization of the artifact.

  * `Definitions.lean` reuses the kernel model
    `ChemLean.Kernel.ArrheniusInterface` (frequency factor `A`, activation
    energy `Ea`, physical constants including `R`, and the kernel rate constant
    `ArrheniusInterface.rateConstant` with `rateConstant_pos`) and adds the plot
    coordinates: `inverseTemperature` (`1/T`), `plotSlope` (`-Ea/R`),
    `plotIntercept` (`ln A`), `logRateConstant` (`ln k`), `plotLine` (the same
    line packaged as the shared kernel `AffineResponse`), `rateRatio`
    (`k₂/k₁`) and `SameKineticChannel` (equal `A`, `Ea`, `R`).  No kernel
    concept is redefined.
  * `Proofs.lean` proves the card's identities: the logarithmic form
    (`log_rateConstant`), the affine plot form (`plot_eq_affine`,
    `plot_eq_response`), the two-point plot slope (`two_point_plot_slope`,
    reusing the kernel `AffineResponse.two_point_slope`), the two-temperature
    logarithmic formula (`two_temperature_log_ratio`), its exponentiated form
    (`two_temperature_ratio_exp`), the two-temperature extraction of `Ea`
    (`activationEnergy_from_two_temperatures`), the nonpositivity of the slope
    for `Ea ≥ 0` (`arrhenius_slope_nonpos`), monotonicity and strict
    monotonicity of `k` in `T` (`rateConstant_mono`,
    `rateConstant_strictMono`), and the cross-parameter constancy version of the
    two-temperature identity (`two_temperature_log_ratio_of_same_channel`).
  * `Statements.lean` states the card-level capstone `arrhenius_main`, which
    collects the logarithmic, affine, two-temperature and extraction identities
    together with monotonicity, and provides the concrete witness
    `witnessInterface`/`witness_main` whose evaluated values (`ln k(1) = -1/2`,
    `ln(k(2)/k(1)) = 1/4`, `k(1) < k(2)`, slope `-1/2`, intercept `0`,
    `Ea = 1`) show that the hypotheses are simultaneously satisfiable and the
    formulas are not vacuous.
  * `Theory.lean` (this file) is the entry point that imports the artifact.

  Fidelity.  `Ea ≥ 0` and `T > 0` are explicit hypotheses of the statements, as
  the card requires; the kernel interface only supplies `A > 0` and `R > 0`.
  The card's fitting-interval constancy of `A` and `Ea` is represented by using
  one `ArrheniusInterface` for both temperatures, and is exported explicitly by
  `SameKineticChannel` and `two_temperature_log_ratio_of_same_channel`.  The
  logarithms `ln k`, `ln A` are taken of the dimensionless numerical values of
  the rate constant in a declared rate-constant unit; this convention is
  recorded in `report.json`.  Statements about parallel mechanisms, tunnelling
  and temperature-dependent prefactors are not formalized, in line with the
  card's scope note.

  理论卡 TH-000165 —— 速率常数的 Arrhenius 温度依赖，根模块（入口）。

  理论卡陈述：对服从 Arrhenius 模型的反应，速率常数为
  `k = A exp(-Ea/(RT))`，其中频率因子 `A`、摩尔活化能 `Ea ≥ 0`、气体常数 `R`、
  绝对温度 `T > 0`。取对数得 `ln k = ln A - (Ea/R)(1/T)`，因此 `ln k` 对 `1/T`
  的图是斜率为 `-Ea/R`、截距为 `ln A` 的直线。两个温度下
  `ln(k₂/k₁) = -(Ea/R)(1/T₂ - 1/T₁)`，可以反解出 `Ea`。理论卡明确把这些恒等式
  限制在单一有效动力学通道、且 `A` 与 `Ea` 在拟合区间内恒定的情形；平行机制、
  隧穿及显著温度依赖的前因子不在模型范围内。

  工件组织：

  * `Definitions.lean` 复用 kernel 模型 `ChemLean.Kernel.ArrheniusInterface`
    （频率因子 `A`、活化能 `Ea`、含 `R` 的物理常数，以及 kernel 速率常数
    `ArrheniusInterface.rateConstant` 与 `rateConstant_pos`），并加入绘图坐标：
    `inverseTemperature`（`1/T`）、`plotSlope`（`-Ea/R`）、
    `plotIntercept`（`ln A`）、`logRateConstant`（`ln k`）、`plotLine`
    （把同一条直线包装为共享 kernel 的 `AffineResponse`）、`rateRatio`
    （`k₂/k₁`）与 `SameKineticChannel`（`A`、`Ea`、`R` 相同）。不重新定义任何
    kernel 概念。
  * `Proofs.lean` 证明理论卡的恒等式：对数形式（`log_rateConstant`）、仿射图
    形式（`plot_eq_affine`、`plot_eq_response`）、两点图斜率
    （`two_point_plot_slope`，复用 kernel 的 `AffineResponse.two_point_slope`）、
    两温度对数公式（`two_temperature_log_ratio`）、其指数形式
    （`two_temperature_ratio_exp`）、两温度求 `Ea`（`activationEnergy_from_two_temperatures`）、
    `Ea ≥ 0` 时斜率的非正性（`arrhenius_slope_nonpos`）、`k` 对 `T` 的单调性
    与严格单调性（`rateConstant_mono`、`rateConstant_strictMono`），以及跨参数
    恒定性版本的两温度恒等式（`two_temperature_log_ratio_of_same_channel`）。
  * `Statements.lean` 陈述理论卡层面的总定理 `arrhenius_main`，汇集对数、仿射、
    两温度与求活化能恒等式及单调性，并给出具体见证
    `witnessInterface`/`witness_main`。其求值（`ln k(1) = -1/2`、
    `ln(k(2)/k(1)) = 1/4`、`k(1) < k(2)`、斜率 `-1/2`、截距 `0`、
    `Ea = 1`）说明假设可同时满足、公式非空。
  * `Theory.lean`（本文件）是导入工件的入口。

  忠实性：`Ea ≥ 0` 与 `T > 0` 是陈述的显式假设，符合理论卡要求；kernel 接口
  只提供 `A > 0` 与 `R > 0`。理论卡的拟合区间 `A`、`Ea` 恒定由对两个温度使用
  同一个 `ArrheniusInterface` 表示，并通过 `SameKineticChannel` 与
  `two_temperature_log_ratio_of_same_channel` 显式导出。对数 `ln k`、`ln A`
  作用于速率常数在声明单位下的无量纲数值；该约定记录在 `report.json` 中。
  平行机制、隧穿与温度依赖前因子的陈述不在形式化范围内，符合理论卡的范围说明。
-/
import Statements

set_option autoImplicit false
