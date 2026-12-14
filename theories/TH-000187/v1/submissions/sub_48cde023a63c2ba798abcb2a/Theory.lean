/-
  Theory TH-000187 — Faraday Electrolysis Laws and Charge–Matter Equivalence
  Root module.

  The card states that for an electrode half-reaction transferring `ν > 0`
  electrons per formula unit of product `j`, with `F = N_A e` the Faraday
  constant and `Q = ∫₀ᵗ I(τ) dτ` the positive transferred charge, unit faradaic
  efficiency gives `n_j = Q / (ν F)` and `m_j = M_j Q / (ν F)`; that for constant
  current `Q = I t` and `n_j = I t / (ν F)`; that products formed separately by
  the same charge satisfy `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`; and that a
  partial efficiency `0 ≤ η_j ≤ 1` replaces `Q` by `η_j Q`.

  This artifact formalises the card's objects and claims:

  * the channel model `FARADAY.FaradaicChannel` (kernel constants carrying
    `F = N_A e`, electron number `ν > 0`, molar mass `M > 0`) and the
    two-step construction of the product amount (charge conservation
    `n_e = Q / F`, then electron stoichiometry `n_j = n_e / ν`);
  * the primary theorem `FARADAY.faraday_laws`: charge conservation and
    stoichiometry give `n_j = Q / (ν F)` and `m_j = M_j Q / (ν F)`, together
    with the characterization `FARADAY.amount_eq_iff_conservation` and the
    charge–matter equivalences `FARADAY.charge_matter_equivalence` and
    `FARADAY.mass_charge_equivalence`;
  * the charge integral `FARADAY.chargeOfCurrent` with the constant-current
    results `FARADAY.chargeOfCurrent_const`, `FARADAY.constant_current_amount`,
    `FARADAY.constant_current_mass`, the fundamental-theorem evaluation
    `FARADAY.chargeOfCurrent_linear`, and the additivity and positivity results
    `FARADAY.chargeOfCurrent_split`, `FARADAY.chargeOfCurrent_nonneg`;
  * the second law `FARADAY.second_law_equivalent_weight` and
    `FARADAY.second_law`;
  * the partial-efficiency results `FARADAY.amountWithEfficiency_eq`,
    `FARADAY.amountWithEfficiency_le_unit` and the explicit charge partition
    `FARADAY.partition_charge_conservation`;
  * the microscopic route `FARADAY.amount_of_electron_count` through
    `F = N_A e`;
  * concrete witness checks on the SI-defined constants and the copper and
    silver channels (`Proofs/Checks.lean`).

  The formalisation is restricted to the fixed-stoichiometry faradaic
  electrode-conversion model.  Capacitive charging dynamics, side-reaction
  kinetics and time-dependent efficiency are not formalized; the card's
  requirement of explicit charge partitioning is represented by the partition
  theorem.  Nothing is claimed about the accuracy of the model for any
  particular cell.

  理论卡 TH-000187 —— Faraday 电解定律与电荷-物质当量关系，根模块。

  卡片陈述：对每生成一化学式单位产物 `j` 需转移 `ν > 0` 个电子的电极半反应，
  `F = N_A e` 为 Faraday 常量，`Q = ∫₀ᵗ I(τ) dτ` 为通过该半反应的正电荷量；单位
  Faraday 效率下 `n_j = Q / (ν F)`、`m_j = M_j Q / (ν F)`；恒电流下 `Q = I t` 且
  `n_j = I t / (ν F)`；相同电荷下分别形成的不同产物满足
  `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`；部分效率 `0 ≤ η_j ≤ 1` 时以 `η_j Q` 替代 `Q`。

  本工件形式化卡片的对象与论断：通道模型 `FARADAY.FaradaicChannel`（含 `F = N_A e` 的
  kernel 常量、电子数 `ν > 0`、摩尔质量 `M > 0`）以及产物量的两步构造（电荷守恒
  `n_e = Q / F`，再电子化学计量 `n_j = n_e / ν`）；主定理 `FARADAY.faraday_laws`
  （由电荷守恒与化学计量得 `n_j = Q / (ν F)` 与 `m_j = M_j Q / (ν F)`），以及刻画定理
  `FARADAY.amount_eq_iff_conservation` 与电荷-物质当量
  `FARADAY.charge_matter_equivalence`、`FARADAY.mass_charge_equivalence`；电荷积分
  `FARADAY.chargeOfCurrent` 及恒电流结果 `FARADAY.chargeOfCurrent_const`、
  `FARADAY.constant_current_amount`、`FARADAY.constant_current_mass`、微积分基本定理
  求值 `FARADAY.chargeOfCurrent_linear`、可加性与非负性
  `FARADAY.chargeOfCurrent_split`、`FARADAY.chargeOfCurrent_nonneg`；第二定律
  `FARADAY.second_law_equivalent_weight` 与 `FARADAY.second_law`；部分效率结果
  `FARADAY.amountWithEfficiency_eq`、`FARADAY.amountWithEfficiency_le_unit` 与显式
  电荷分配 `FARADAY.partition_charge_conservation`；经 `F = N_A e` 的微观路径
  `FARADAY.amount_of_electron_count`；以及在 SI 定义常量与铜、银通道上的具体见证检查
  （`Proofs/Checks.lean`）。

  形式化限于固定化学计量的 Faraday 电极转换模型。电容充电动力学、副反应动力学与随时间
  变化的效率未被形式化；卡片要求的显式电荷分配由分配定理体现。本工件不声称该模型对任何
  具体电池的适用精度。
-/
import Definitions
import Proofs
import Statements
