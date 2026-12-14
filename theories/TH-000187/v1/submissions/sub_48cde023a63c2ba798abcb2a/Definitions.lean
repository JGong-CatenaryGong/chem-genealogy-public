/-
  Theory TH-000187 — Faraday Electrolysis Laws and Charge–Matter Equivalence
  Definitions module.

  The card fixes the following objects.  For an electrode half-reaction in which
  `ν > 0` electrons are transferred per formula unit of product `j`, `ν` is
  dimensionless, `F = N_A e` is the Faraday constant in `C mol⁻¹` (with `N_A`
  Avogadro's constant and `e` the elementary charge), and
  `Q = ∫₀ᵗ I(τ) dτ` is the positive charge transferred through that half-reaction
  in coulombs.  With unit faradaic efficiency for this channel, conservation of
  charge and stoichiometry give `n_j = Q / (ν F)` in moles and
  `m_j = M_j Q / (ν F)` in kilograms, where `M_j` is the molar mass in
  `kg mol⁻¹`.  For constant current `I`, `Q = I t` and `n_j = I t / (ν F)`.
  For different products formed separately by the same charge `Q` at unit
  efficiency, `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`.  If only a fraction `η_j`
  of the total measured charge goes to channel `j`, `Q` is replaced by `η_j Q`
  with `0 ≤ η_j ≤ 1`.

  This module supplies the model data:

  * `FARADAY.molarMassDim` and the dimensional identities `FARADAY.charge_dim_eq`,
    `FARADAY.faraday_dim_eq`, `FARADAY.amount_dim_eq`, `FARADAY.mass_dim_eq`,
    which record that `n_j` has the dimension of amount of substance and `m_j`
    the dimension of mass;
  * `FARADAY.FaradaicChannel` — one faradaic half-reaction channel: the kernel
    constants `PhysicalConstants` (which carry `F = N_A e`), the electron number
    `ν > 0` per formula unit, the molar mass `M > 0`, and the kernel
    `QuantityConvention`;
  * `FARADAY.FaradaicChannel.faraday`, `electronMoles`, `amountOfCharge`,
    `massOfAmount`, `massOfCharge`, `equivalentWeight`,
    `amountWithEfficiency`, `massWithEfficiency`, `amountOfCurrent`,
    `massOfCurrent` — the quantities of the card, built through the two
    physical steps of the card (charge conservation, then electron
    stoichiometry) rather than through the closed form;
  * `FARADAY.chargeOfCurrent` — the card's `Q = ∫₀ᵗ I(τ) dτ`;
  * `FARADAY.ChargeConservation`, `FARADAY.ElectronStoichiometry`,
    `FARADAY.MolarMassRelation`, `FARADAY.IsFaradaicEfficiency`,
    `FARADAY.UnitFaradaicEfficiency` — the card's premises as explicit
    predicates;
  * `FARADAY.FaradaicConversion` — the bundled conversion record carrying the
    three premises as explicit fields;
  * `FARADAY.witnessConstants`, `FARADAY.witnessCopper`,
    `FARADAY.witnessSilver` — a concrete model with the SI-defined constants,
    used for the non-vacuity checks.

  理论卡 TH-000187 —— Faraday 电解定律与电荷-物质当量关系，定义模块。

  卡片固定如下对象：对每生成一化学式单位产物 `j` 需转移 `ν > 0` 个电子的电极半反应，
  `ν` 无量纲，`F = N_A e` 为以 `C mol⁻¹` 计的 Faraday 常量（`N_A` 为 Avogadro 常量，
  `e` 为元电荷），`Q = ∫₀ᵗ I(τ) dτ` 为通过该半反应的正电荷量（库仑）。在该通道具有
  单位 Faraday 效率时，由电荷守恒和化学计量关系得 `n_j = Q / (ν F)`（摩尔）与
  `m_j = M_j Q / (ν F)`（千克），其中 `M_j` 为以 `kg mol⁻¹` 计的摩尔质量。恒电流 `I`
  下 `Q = I t` 且 `n_j = I t / (ν F)`。不同产物分别在相同电荷 `Q` 和单位效率下形成时，
  `m_i / m_j = (M_i / ν_i) / (M_j / ν_j)`。若总测量电荷中只有分数 `η_j` 进入通道 `j`，
  则以 `η_j Q` 替代 `Q`，其中 `0 ≤ η_j ≤ 1`。

  本模块提供模型数据：`FARADAY.molarMassDim` 与量纲恒等式；`FARADAY.FaradaicChannel`
  （一个 Faraday 半反应通道：kernel 常量 `PhysicalConstants`，其中已含 `F = N_A e`；
  每化学式单位的电子数 `ν > 0`；摩尔质量 `M > 0`；kernel 的 `QuantityConvention`）；
  卡片中的各个量（按“电荷守恒 → 电子化学计量”两步构造，而不是直接取闭式）；
  `FARADAY.chargeOfCurrent`（卡片的 `Q = ∫₀ᵗ I(τ) dτ`）；作为显式谓词的卡片前提
  `FARADAY.ChargeConservation`、`FARADAY.ElectronStoichiometry`、
  `FARADAY.MolarMassRelation`、`FARADAY.IsFaradaicEfficiency`、
  `FARADAY.UnitFaradaicEfficiency`；把三条前提作为显式字段的转换记录
  `FARADAY.FaradaicConversion`；以及用于非空性检查的具体模型
  `FARADAY.witnessConstants`、`FARADAY.witnessCopper`、`FARADAY.witnessSilver`。
-/
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FARADAY

open ChemLean.Kernel MeasureTheory

/-! ### Dimensional bookkeeping of the card's quantities -/

/-- Dimension of molar mass, `kg mol⁻¹`: mass divided by amount of substance.
    The kernel provides `Dimension.mass` and `Dimension.invAmount` but no named
    molar-mass dimension, so it is assembled here. -/
def molarMassDim : Dimension := Dimension.mass + Dimension.invAmount

/-- Charge is current times time: `[Q] = I T`. -/
theorem charge_dim_eq : Dimension.charge = Dimension.current + Dimension.time := by decide

/-- The Faraday constant has the dimension of molar charge, `C mol⁻¹`. -/
theorem faraday_dim_eq : Dimension.molarCharge = Dimension.charge - Dimension.amount := by
  decide

/-- Dividing a charge by a molar charge leaves an amount of substance: `[n_j] = N`. -/
theorem amount_dim_eq : Dimension.charge - Dimension.molarCharge = Dimension.amount := by
  decide

/-- A molar mass times an amount of substance is a mass: `[m_j] = M`. -/
theorem mass_dim_eq : molarMassDim + (Dimension.charge - Dimension.molarCharge) =
    Dimension.mass := by decide

/-! ### The card's charge integral -/

/-- The card's transferred charge `Q = ∫₀ᵗ I(τ) dτ` in coulombs. -/
noncomputable def chargeOfCurrent (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, I τ

/-! ### The faradaic half-reaction channel -/

/-- One faradaic half-reaction channel: the kernel physical constants (which
    carry the Faraday constant `F = N_A e`), the number `ν > 0` of electrons
    transferred per formula unit of product `j`, the molar mass `M > 0` of that
    product, and the kernel quantity convention.

    通道模型：kernel 物理常量（含 `F = N_A e`）、每化学式单位产物 `j` 转移的电子数
    `ν > 0`、该产物的摩尔质量 `M > 0`，以及 kernel 的量约定。 -/
structure FaradaicChannel where
  /-- The kernel constants; `constants.F` is the Faraday constant. -/
  constants : PhysicalConstants
  /-- Electrons transferred per formula unit of product, dimensionless. -/
  ν : ℝ
  /-- The card's `ν > 0`. -/
  ν_pos : 0 < ν
  /-- Molar mass of the product in `kg mol⁻¹`. -/
  M : ℝ
  /-- Molar masses are positive. -/
  M_pos : 0 < M
  /-- Symbol / unit / reference-state convention of the channel. -/
  convention : QuantityConvention := {
    symbol := "n_j = Q / (ν F), m_j = M_j Q / (ν F)"
    unit := "mol, kg (Q in C, F in C mol^-1, M_j in kg mol^-1)"
    reference := "unit faradaic efficiency, fixed electron stoichiometry, no uncounted charge storage"
  }

namespace FaradaicChannel

/-- The Faraday constant `F` of the channel, in `C mol⁻¹`. -/
def faraday (c : FaradaicChannel) : ℝ := c.constants.F

/-- The card's `F = N_A e`. -/
theorem faraday_eq (c : FaradaicChannel) :
    c.faraday = c.constants.NA * c.constants.eCharge := c.constants.F_eq

theorem faraday_pos (c : FaradaicChannel) : 0 < c.faraday := c.constants.F_pos

theorem faraday_ne_zero (c : FaradaicChannel) : c.faraday ≠ 0 := ne_of_gt c.faraday_pos

theorem ν_ne_zero (c : FaradaicChannel) : c.ν ≠ 0 := ne_of_gt c.ν_pos

theorem M_ne_zero (c : FaradaicChannel) : c.M ≠ 0 := ne_of_gt c.M_pos

theorem ν_faraday_pos (c : FaradaicChannel) : 0 < c.ν * c.faraday :=
  mul_pos c.ν_pos c.faraday_pos

theorem ν_faraday_ne_zero (c : FaradaicChannel) : c.ν * c.faraday ≠ 0 :=
  ne_of_gt c.ν_faraday_pos

/-- Moles of electrons carried by the charge `Q`: charge conservation,
    `n_e = Q / F`. -/
noncomputable def electronMoles (c : FaradaicChannel) (Q : ℝ) : ℝ := Q / c.faraday

/-- Moles of product `j` formed at unit faradaic efficiency: `ν` electrons per
    formula unit, so `n_j = n_e / ν`.  This is the card's two-step construction
    (charge conservation, then stoichiometry), not the closed form. -/
noncomputable def amountOfCharge (c : FaradaicChannel) (Q : ℝ) : ℝ :=
  c.electronMoles Q / c.ν

/-- Mass of `n` moles of product: `m = M n`. -/
noncomputable def massOfAmount (c : FaradaicChannel) (n : ℝ) : ℝ := c.M * n

/-- Mass of product formed at unit faradaic efficiency by the charge `Q`. -/
noncomputable def massOfCharge (c : FaradaicChannel) (Q : ℝ) : ℝ :=
  c.massOfAmount (c.amountOfCharge Q)

/-- Chemical equivalent weight `M / ν` (mass per mole of electrons), the
    quantity compared in the second law. -/
noncomputable def equivalentWeight (c : FaradaicChannel) : ℝ := c.M / c.ν

/-- Amount formed when only the fraction `η` of the measured charge enters the
    channel: the card's replacement of `Q` by `η Q`. -/
noncomputable def amountWithEfficiency (c : FaradaicChannel) (η Q : ℝ) : ℝ :=
  c.amountOfCharge (η * Q)

/-- Mass formed when only the fraction `η` of the measured charge enters the
    channel. -/
noncomputable def massWithEfficiency (c : FaradaicChannel) (η Q : ℝ) : ℝ :=
  c.massOfCharge (η * Q)

/-- Amount formed by the current profile `I` over `[0, t]`. -/
noncomputable def amountOfCurrent (c : FaradaicChannel) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  c.amountOfCharge (chargeOfCurrent I t)

/-- Mass formed by the current profile `I` over `[0, t]`. -/
noncomputable def massOfCurrent (c : FaradaicChannel) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  c.massOfCharge (chargeOfCurrent I t)

end FaradaicChannel

/-! ### The card's premises as explicit predicates -/

/-- Charge conservation for the channel: the transferred charge equals the
    moles of electrons times the Faraday constant, `Q = n_e F`. -/
def ChargeConservation (c : FaradaicChannel) (Q n_e : ℝ) : Prop := Q = n_e * c.faraday

/-- Electron stoichiometry of the half-reaction: `ν` electrons per formula unit
    of product, `n_e = ν n_j`. -/
def ElectronStoichiometry (c : FaradaicChannel) (n_e n_j : ℝ) : Prop := n_e = c.ν * n_j

/-- Definition of the molar mass: `m_j = M_j n_j`. -/
def MolarMassRelation (c : FaradaicChannel) (n_j m_j : ℝ) : Prop := m_j = c.M * n_j

/-- A faradaic efficiency is a fraction of the measured charge, `0 ≤ η ≤ 1`. -/
def IsFaradaicEfficiency (η : ℝ) : Prop := 0 ≤ η ∧ η ≤ 1

/-- Unit faradaic efficiency: the whole measured charge enters the channel. -/
def UnitFaradaicEfficiency (η : ℝ) : Prop := η = 1

/-! ### The bundled conversion record -/

/-- A faradaic conversion of the channel `c`: the transferred charge `Q > 0`,
    the moles of electrons `n_e`, the moles of product `n_j` and the product mass
    `m_j`, together with the card's three premises as explicit fields.

    转换记录：电荷 `Q > 0`、电子物质的量 `n_e`、产物物质的量 `n_j`、产物质量 `m_j`，
    以及作为显式字段的卡片三条前提（电荷守恒、电子化学计量、摩尔质量定义）。 -/
structure FaradaicConversion (c : FaradaicChannel) where
  /-- The positive charge transferred through the half-reaction, in coulombs. -/
  Q : ℝ
  /-- The card's "positive charge transferred". -/
  Q_pos : 0 < Q
  /-- Moles of electrons. -/
  n_e : ℝ
  /-- Moles of product `j`. -/
  n_j : ℝ
  /-- Mass of product `j` in kilograms. -/
  m_j : ℝ
  /-- Charge conservation `Q = n_e F`. -/
  charge_conservation : ChargeConservation c Q n_e
  /-- Electron stoichiometry `n_e = ν n_j`. -/
  electron_stoichiometry : ElectronStoichiometry c n_e n_j
  /-- Molar mass relation `m_j = M_j n_j`. -/
  molar_mass : MolarMassRelation c n_j m_j

/-! ### A concrete model with the SI-defined constants -/

/-- Avogadro constant `N_A = 6.02214076 × 10²³ mol⁻¹` (SI defining constant). -/
noncomputable def witnessNA : ℝ := 602214076 * 10 ^ 15

/-- Elementary charge `e = 1.602176634 × 10⁻¹⁹ C` (SI defining constant). -/
noncomputable def witnessE : ℝ := 1602176634 / 10 ^ 28

/-- Boltzmann constant `k_B = 1.380649 × 10⁻²³ J K⁻¹` (SI defining constant). -/
noncomputable def witnessKB : ℝ := 1380649 / 10 ^ 29

/-- Planck constant `h = 6.62607015 × 10⁻³⁴ J s` (SI defining constant). -/
noncomputable def witnessH : ℝ := 662607015 / 10 ^ 42

/-- Speed of light `c = 299792458 m s⁻¹` (SI defining constant). -/
noncomputable def witnessC : ℝ := 299792458

/-- The kernel constants instantiated with the SI defining constants, so that
    `F = N_A e` and `R = N_A k_B` hold by construction. -/
noncomputable def witnessConstants : PhysicalConstants where
  R := witnessNA * witnessKB
  F := witnessNA * witnessE
  kB := witnessKB
  NA := witnessNA
  eCharge := witnessE
  h := witnessH
  cLight := witnessC
  R_pos := by norm_num [witnessNA, witnessKB]
  F_pos := by norm_num [witnessNA, witnessE]
  kB_pos := by norm_num [witnessKB]
  NA_pos := by norm_num [witnessNA]
  eCharge_pos := by norm_num [witnessE]
  h_pos := by norm_num [witnessH]
  cLight_pos := by norm_num [witnessC]
  R_eq := rfl
  F_eq := rfl

/-- Copper deposition channel `Cu²⁺ + 2 e⁻ → Cu`: `ν = 2`, molar mass
    `63.5 g mol⁻¹`. -/
noncomputable def witnessCopper : FaradaicChannel where
  constants := witnessConstants
  ν := 2
  M := 635 / 10000
  ν_pos := by norm_num
  M_pos := by norm_num

/-- Silver deposition channel `Ag⁺ + e⁻ → Ag`: `ν = 1`, molar mass
    `107.9 g mol⁻¹`. -/
noncomputable def witnessSilver : FaradaicChannel where
  constants := witnessConstants
  ν := 1
  M := 1079 / 10000
  ν_pos := by norm_num
  M_pos := by norm_num

end FARADAY
