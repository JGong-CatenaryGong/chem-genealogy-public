/-
  Theory TH-000187 — Faraday Electrolysis Laws and Charge–Matter Equivalence
  Concrete witness checks.

  This module instantiates the model on the concrete channels of
  `Definitions.lean` (the SI-defined constants `N_A`, `e`, `k_B`, `h`, `c`, with
  `F = N_A e` by construction; copper `ν = 2`, `M = 63.5 g mol⁻¹`; silver
  `ν = 1`, `M = 107.9 g mol⁻¹`).  The checks show that the hypotheses of the
  primary theorem are satisfiable, that the card's closed forms give the expected
  numerical values, and that the second law, the efficiency replacement and the
  charge partition are non-degenerate.

  理论卡 TH-000187 —— Faraday 电解定律与电荷-物质当量关系，具体见证检查。

  本模块在 `Definitions.lean` 的具体通道上实例化模型（SI 定义常量 `N_A`、`e`、`k_B`、
  `h`、`c`，按构造有 `F = N_A e`；铜 `ν = 2`、`M = 63.5 g mol⁻¹`；银 `ν = 1`、
  `M = 107.9 g mol⁻¹`）。这些检查表明主定理的假设可满足、卡片的闭式给出预期的数值，
  并且第二定律、效率替换与电荷分配都不是退化的。
-/
import Definitions
import Proofs.Core

namespace FARADAY

open ChemLean.Kernel MeasureTheory

/-! ### Concrete data of the witness model -/

theorem witnessCopper_ν : witnessCopper.ν = 2 := rfl

theorem witnessCopper_M : witnessCopper.M = 635 / 10000 := rfl

theorem witnessCopper_constants : witnessCopper.constants = witnessConstants := rfl

theorem witnessSilver_ν : witnessSilver.ν = 1 := rfl

theorem witnessSilver_M : witnessSilver.M = 1079 / 10000 := rfl

theorem witnessSilver_constants : witnessSilver.constants = witnessConstants := rfl

/-- The SI defining constants give the Faraday constant
    `F = 96485.3321233100184 C mol⁻¹`. -/
theorem witness_faraday_value :
    witnessCopper.faraday = 120606665154137523 / 1250000000000 := by
  rw [FaradaicChannel.faraday]
  norm_num [witnessCopper, witnessConstants, witnessNA, witnessE]

/-! ### The first law on the witness channels -/

/-- Two faradays of charge deposit one mole of copper. -/
theorem witness_copper_amount :
    witnessCopper.amountOfCharge (2 * witnessCopper.faraday) = 1 := by
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  rw [amountOfCharge_eq, witnessCopper_ν]
  field_simp

/-- Two faradays of charge deposit `63.5 g` of copper. -/
theorem witness_copper_mass :
    witnessCopper.massOfCharge (2 * witnessCopper.faraday) = 635 / 10000 := by
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  rw [massOfCharge_eq, witnessCopper_ν, witnessCopper_M]
  field_simp

/-- One faraday of charge deposits one mole of silver. -/
theorem witness_silver_amount :
    witnessSilver.amountOfCharge witnessSilver.faraday = 1 := by
  have hF : witnessSilver.faraday ≠ 0 := witnessSilver.faraday_ne_zero
  rw [amountOfCharge_eq, witnessSilver_ν]
  field_simp

/-- One faraday of charge deposits `107.9 g` of silver. -/
theorem witness_silver_mass :
    witnessSilver.massOfCharge witnessSilver.faraday = 1079 / 10000 := by
  have hF : witnessSilver.faraday ≠ 0 := witnessSilver.faraday_ne_zero
  rw [massOfCharge_eq, witnessSilver_ν, witnessSilver_M]
  field_simp

/-! ### Non-vacuity of the primary theorem -/

/-- The premises of `FARADAY.faraday_laws` are satisfied by concrete data:
    two faradays of charge, two moles of electrons, one mole of copper and
    `63.5 g` of copper. -/
theorem witness_faraday_laws :
    ∃ (n_e n_j m_j : ℝ),
      ChargeConservation witnessCopper (2 * witnessCopper.faraday) n_e ∧
      ElectronStoichiometry witnessCopper n_e n_j ∧
      MolarMassRelation witnessCopper n_j m_j ∧
      n_j = 1 ∧ m_j = 635 / 10000 := by
  refine ⟨2, 1, 635 / 10000, ?_, ?_, ?_, rfl, rfl⟩
  · unfold ChargeConservation
    ring
  · unfold ElectronStoichiometry
    rw [witnessCopper_ν]
    norm_num
  · unfold MolarMassRelation
    rw [witnessCopper_M]
    norm_num

/-- Instantiating the primary theorem on the copper channel: any data satisfying
    the card's premises must give one mole and `63.5 g` of copper. -/
theorem witness_primary_instance :
    ∀ (n_e n_j m_j : ℝ),
      ChargeConservation witnessCopper (2 * witnessCopper.faraday) n_e →
      ElectronStoichiometry witnessCopper n_e n_j →
      MolarMassRelation witnessCopper n_j m_j →
      n_j = 1 ∧ m_j = 635 / 10000 := by
  intro n_e n_j m_j hcharge hstoich hmass
  have h := faraday_laws witnessCopper (2 * witnessCopper.faraday) n_e n_j m_j
    hcharge hstoich hmass
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  refine ⟨?_, ?_⟩
  · rw [h.1, witnessCopper_ν]
    field_simp
  · rw [h.2, witnessCopper_ν, witnessCopper_M]
    field_simp

/-- The bundled conversion record is inhabited by the copper witness data. -/
theorem witness_conversion_amount :
    (FaradaicConversion.ofCharge witnessCopper (2 * witnessCopper.faraday)
      (mul_pos (by norm_num) witnessCopper.faraday_pos)).n_j = 1 := by
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  have h := (FaradaicConversion.ofCharge_spec witnessCopper (2 * witnessCopper.faraday)
    (mul_pos (by norm_num) witnessCopper.faraday_pos)).1
  rw [h, witnessCopper_ν]
  field_simp

/-! ### Constant and non-constant current on the witness channel -/

/-- A constant current of one faraday per second over two seconds deposits one
    mole of copper: the integral route to the first law. -/
theorem witness_copper_const_current :
    witnessCopper.amountOfCurrent (fun _ => witnessCopper.faraday) 2 = 1 := by
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  rw [constant_current_amount, witnessCopper_ν]
  field_simp

/-- A current growing as `I(τ) = 2τ` transfers `Q = t²`, hence `2 / F` moles of
    copper over two seconds. -/
theorem witness_copper_linear_current :
    witnessCopper.amountOfCurrent (fun τ => 2 * τ) 2 = 2 / witnessCopper.faraday := by
  unfold FaradaicChannel.amountOfCurrent
  rw [chargeOfCurrent_linear, amountOfCharge_eq, witnessCopper_ν]
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  field_simp

/-! ### The second law on the witness channels -/

/-- The copper/silver mass ratio equals the ratio of equivalent weights. -/
theorem witness_second_law (Q : ℝ) (hQ : 0 < Q) :
    witnessCopper.massOfCharge Q / witnessSilver.massOfCharge Q =
      (witnessCopper.M / witnessCopper.ν) / (witnessSilver.M / witnessSilver.ν) :=
  second_law_equivalent_weight witnessCopper witnessSilver rfl Q hQ

/-- The equivalent-weight ratio of the witness channels is `635 / 2158`. -/
theorem witness_equivalent_weight_value :
    (witnessCopper.M / witnessCopper.ν) / (witnessSilver.M / witnessSilver.ν) = 635 / 2158 := by
  rw [witnessCopper_M, witnessCopper_ν, witnessSilver_M, witnessSilver_ν]
  norm_num

/-- The equivalent-weight ratio of the witness channels is not `1`, so the second
    law is not degenerate. -/
theorem witness_equivalent_weight_ne_one :
    (witnessCopper.M / witnessCopper.ν) / (witnessSilver.M / witnessSilver.ν) ≠ 1 := by
  rw [witnessCopper_M, witnessCopper_ν, witnessSilver_M, witnessSilver_ν]
  norm_num

/-! ### Efficiency and charge partitioning on the witness channels -/

/-- At half efficiency, two faradays deposit half a mole of copper. -/
theorem witness_copper_half_efficiency :
    witnessCopper.amountWithEfficiency (1 / 2) (2 * witnessCopper.faraday) = 1 / 2 := by
  have hF : witnessCopper.faraday ≠ 0 := witnessCopper.faraday_ne_zero
  rw [amountWithEfficiency_eq, witnessCopper_ν]
  field_simp

/-- Half efficiency forms no more copper than unit efficiency. -/
theorem witness_half_efficiency_le :
    witnessCopper.amountWithEfficiency (1 / 2) (2 * witnessCopper.faraday) ≤
      witnessCopper.amountOfCharge (2 * witnessCopper.faraday) :=
  amountWithEfficiency_le_unit witnessCopper ⟨by norm_num, by norm_num⟩
    (le_of_lt (mul_pos (by norm_num) witnessCopper.faraday_pos))

/-- Splitting a measured charge equally between the copper and silver channels
    accounts for the whole charge. -/
theorem witness_partition (Q : ℝ) :
    witnessCopper.ν * witnessCopper.faraday * witnessCopper.amountWithEfficiency (1 / 2) Q +
      witnessSilver.ν * witnessSilver.faraday * witnessSilver.amountWithEfficiency (1 / 2) Q = Q :=
  partition_two_channels witnessCopper witnessSilver (1 / 2) (1 / 2) Q (by norm_num)

end FARADAY
