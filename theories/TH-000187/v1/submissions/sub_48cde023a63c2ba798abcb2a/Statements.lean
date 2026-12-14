/-
  Theory TH-000187 — Faraday Electrolysis Laws and Charge–Matter Equivalence
  Public statements module.

  The model data are fixed in `Definitions.lean`: the faradaic half-reaction
  channel `FARADAY.FaradaicChannel` (kernel constants carrying `F = N_A e`, the
  electron number `ν > 0` per formula unit, the molar mass `M > 0`), the channel
  quantities `electronMoles`, `amountOfCharge`, `massOfAmount`, `massOfCharge`,
  `equivalentWeight`, `amountWithEfficiency`, `massWithEfficiency`,
  `amountOfCurrent`, `massOfCurrent`, the charge integral
  `FARADAY.chargeOfCurrent`, the card's premises `FARADAY.ChargeConservation`,
  `FARADAY.ElectronStoichiometry`, `FARADAY.MolarMassRelation`,
  `FARADAY.IsFaradaicEfficiency`, `FARADAY.UnitFaradaicEfficiency`, and the
  bundled record `FARADAY.FaradaicConversion`.

  This module fixes the card's claims as propositions, which `Proofs/Core.lean`
  then discharges:

  * `FARADAY.AmountMassLaw` — the card's central claim: with unit faradaic
    efficiency, charge conservation and stoichiometry give
    `n_j = Q / (ν F)` and `m_j = M_j Q / (ν F)`;
  * `FARADAY.ConstantCurrentLaw` — for constant current `I`, `Q = I t` and
    `n_j = I t / (ν F)`;
  * `FARADAY.EquivalentWeightLaw` — the second law in equivalent-weight form,
    `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)` for products formed separately by
    the same charge `Q` at unit efficiency;
  * `FARADAY.EfficiencyLaw` — replacing `Q` by `η Q` when only the fraction
    `0 ≤ η ≤ 1` of the measured charge enters the channel;
  * `FARADAY.ChargePartitionLaw` — explicit charge partitioning: when the
    measured charge is split among channels with `∑ η = 1`, the channel charges
    add up to `Q` and every channel amount is non-negative;
  * `FARADAY.ElectronCountLaw` — the microscopic route through `F = N_A e`:
    charge quantization, electron counting and Avogadro's constant give the same
    `n_j = Q / (ν F)`.

  The claims concern the fixed-stoichiometry faradaic conversion model only.
  They do not formalize capacitive charging dynamics, side-reaction kinetics,
  time-dependent efficiency, or the accuracy of the model for any particular
  cell.

  理论卡 TH-000187 —— Faraday 电解定律与电荷-物质当量关系，公开陈述模块。

  模型数据由 `Definitions.lean` 固定：Faraday 半反应通道 `FARADAY.FaradaicChannel`
  （含 `F = N_A e` 的 kernel 常量、每化学式单位的电子数 `ν > 0`、摩尔质量 `M > 0`）、
  通道各量 `electronMoles`、`amountOfCharge`、`massOfAmount`、`massOfCharge`、
  `equivalentWeight`、`amountWithEfficiency`、`massWithEfficiency`、
  `amountOfCurrent`、`massOfCurrent`、电荷积分 `FARADAY.chargeOfCurrent`、卡片前提
  `FARADAY.ChargeConservation`、`FARADAY.ElectronStoichiometry`、
  `FARADAY.MolarMassRelation`、`FARADAY.IsFaradaicEfficiency`、
  `FARADAY.UnitFaradaicEfficiency`，以及打包记录 `FARADAY.FaradaicConversion`。

  本模块把卡片的论断固定为命题，由 `Proofs/Core.lean` 证明：

  * `FARADAY.AmountMassLaw` —— 卡片的核心论断：单位 Faraday 效率下，由电荷守恒与
    化学计量得 `n_j = Q / (ν F)` 与 `m_j = M_j Q / (ν F)`；
  * `FARADAY.ConstantCurrentLaw` —— 恒电流 `I` 下 `Q = I t` 且 `n_j = I t / (ν F)`；
  * `FARADAY.EquivalentWeightLaw` —— 第二定律的化学当量形式：相同电荷 `Q`、单位效率下
    分别形成的不同产物满足 `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`；
  * `FARADAY.EfficiencyLaw` —— 只有分数 `0 ≤ η ≤ 1` 的测量电荷进入通道时，以 `η Q`
    替代 `Q`；
  * `FARADAY.ChargePartitionLaw` —— 显式电荷分配：测量电荷按 `∑ η = 1` 分给各通道时，
    各通道电荷之和为 `Q`，且每个通道的产物量为非负；
  * `FARADAY.ElectronCountLaw` —— 经 `F = N_A e` 的微观路径：电荷量子化、电子计数与
    Avogadro 常量给出同一个 `n_j = Q / (ν F)`。

  这些论断只涉及固定化学计量的 Faraday 转换模型；不形式化电容充电动力学、副反应动力学、
  随时间变化的效率，也不声称该模型对任何具体电池的适用精度。
-/
import Definitions

namespace FARADAY

open ChemLean.Kernel MeasureTheory

/-- The card's central claim: with unit faradaic efficiency, charge conservation
    `Q = n_e F` and electron stoichiometry `n_e = ν n_j` give
    `n_j = Q / (ν F)` and, with `m_j = M_j n_j`, `m_j = M_j Q / (ν F)`. -/
def AmountMassLaw (c : FaradaicChannel) : Prop :=
  ∀ (Q n_e n_j m_j : ℝ),
    ChargeConservation c Q n_e → ElectronStoichiometry c n_e n_j → MolarMassRelation c n_j m_j →
      n_j = Q / (c.ν * c.faraday) ∧ m_j = c.M * Q / (c.ν * c.faraday)

/-- The card's constant-current claim: `Q = I t`, hence `n_j = I t / (ν F)`. -/
def ConstantCurrentLaw (c : FaradaicChannel) : Prop :=
  ∀ (I t : ℝ), c.amountOfCurrent (fun _ => I) t = I * t / (c.ν * c.faraday)

/-- The card's second law in equivalent-weight form: for two products formed
    separately by the same charge `Q > 0` at unit efficiency (with the same
    physical constants),
    `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`. -/
def EquivalentWeightLaw (ci cj : FaradaicChannel) : Prop :=
  ci.constants = cj.constants →
    ∀ (Q : ℝ), 0 < Q → ci.massOfCharge Q / cj.massOfCharge Q = (ci.M / ci.ν) / (cj.M / cj.ν)

/-- The card's partial-efficiency claim: if only the fraction `0 ≤ η ≤ 1` of the
    measured charge enters the channel, `Q` is replaced by `η Q`, so the amount
    is `η Q / (ν F) = η · n_j`. -/
def EfficiencyLaw (c : FaradaicChannel) : Prop :=
  ∀ (η Q : ℝ), IsFaradaicEfficiency η →
    c.amountWithEfficiency η Q = η * Q / (c.ν * c.faraday) ∧
      c.amountWithEfficiency η Q = η * c.amountOfCharge Q

/-- The card's explicit charge partitioning: when the measured charge `Q ≥ 0` is
    split among channels with efficiencies `η_i ∈ [0, 1]` summing to `1`, the
    charges `ν_i F n_i` consumed by the channels add up to `Q` and every channel
    amount is non-negative. -/
def ChargePartitionLaw {ι : Type*} (s : Finset ι) (c : ι → FaradaicChannel) : Prop :=
  ∀ (η : ι → ℝ) (Q : ℝ), 0 ≤ Q → (∀ i ∈ s, IsFaradaicEfficiency (η i)) → (∑ i ∈ s, η i = 1) →
    (∑ i ∈ s, (c i).ν * (c i).faraday * (c i).amountWithEfficiency (η i) Q = Q) ∧
      (∀ i ∈ s, 0 ≤ (c i).amountWithEfficiency (η i) Q)

/-- The microscopic route through `F = N_A e`: if the charge is carried by `N_e`
    electrons (`Q = N_e e`), each formula unit of product requires `ν` electrons
    (`N_e = ν N_j`) and the amount of substance is `n_j = N_j / N_A`, then
    `n_j = Q / (ν F)`. -/
def ElectronCountLaw (c : FaradaicChannel) : Prop :=
  ∀ (Q N_e N_j n_j : ℝ),
    Q = N_e * c.constants.eCharge → N_e = c.ν * N_j → n_j = N_j / c.constants.NA →
      n_j = Q / (c.ν * c.faraday)

end FARADAY
