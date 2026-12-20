/-
  Proofs/RightInterface.lean — interface copy of the accepted RIGHT formalization.

  Source provenance:
    theory_no:     TH-000200
    version:       1
    submission_id: sub_13bf053bf9eae693a9813cef
    repo_path:     theories/TH-000200/v1/submissions/sub_13bf053bf9eae693a9813cef
    repo_commit:   f615bb549674eb2a2cf69657ba775897b89ecc72

  The declarations of the accepted formalization are copied verbatim from its
  `Definitions.lean`, `Statements.lean`, `Proofs/Witness.lean`, `Proofs.lean` and
  `Theory.lean` modules; only the `import` lines are hoisted to the top of this
  file. Declaration names, signatures and proofs are unchanged (namespace `ROTOR`).
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Monotone.Basic


/- ===== Copied from Definitions.lean ===== -/
/-
  Definitions for TH-000200: Rigid Rotor and Rotational Energy Spectrum.

  TH-000200 定义层：刚性线性转子的约化质量、转动惯量、约化 Planck 常量、
  转动常量、转动能级、磁量子数集合与简并度、电偶极选择定则与跃迁波数。
  物理常量与量纲/单位接口复用 `ChemLean.Kernel.Units` 与
  `ChemLean.Kernel.Dimensions`。
-/

open ChemLean.Kernel

namespace ROTOR

/-- Dimension of a moment of inertia: mass times length squared (kg m²). -/
def momentOfInertiaDimension : Dimension :=
  Dimension.mass + Dimension.length.pow 2

/-- A rigid linear rotor with fixed internuclear separation `re > 0`, positive
    masses `m1, m2`, and explicit positive physical constants `h` and `c`.
    刚性线性转子模型参数：固定间距 `re > 0`、正质量 `m1, m2` 以及显式正的
    物理常量 `h` 与 `c`。 -/
structure RigidRotor where
  m1 : ℝ
  m2 : ℝ
  re : ℝ
  constants : PhysicalConstants
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  re_pos : 0 < re

namespace RigidRotor

variable (R : RigidRotor)

/-- Reduced mass μ = m₁ m₂ / (m₁ + m₂). -/
noncomputable def reducedMass : ℝ := R.m1 * R.m2 / (R.m1 + R.m2)

/-- Moment of inertia I = μ r_e² in kg m². -/
noncomputable def momentOfInertia : ℝ := R.reducedMass * R.re ^ 2

/-- Reduced Planck constant ħ = h / (2π), derived from the kernel's `h`. -/
noncomputable def hbar : ℝ := R.constants.h / (2 * Real.pi)

/-- Rotational constant B = ħ² / (2I) in joules. -/
noncomputable def rotationalConstant : ℝ := R.hbar ^ 2 / (2 * R.momentOfInertia)

/-- Wavenumber rotational constant B̃ = B / (h c) in m⁻¹. -/
noncomputable def wavenumberConstant : ℝ :=
  R.rotationalConstant / (R.constants.h * R.constants.cLight)

/-- Eigenvalue of L² for angular-momentum quantum number J: ħ² J(J+1). -/
noncomputable def angularMomentumSquaredEigenvalue (J : ℕ) : ℝ :=
  R.hbar ^ 2 * (J : ℝ) * ((J : ℝ) + 1)

/-- Rotational energy level E_J = ħ² J(J+1) / (2I) = L² eigenvalue / (2I). -/
noncomputable def energy (J : ℕ) : ℝ :=
  R.angularMomentumSquaredEigenvalue J / (2 * R.momentOfInertia)

/-- Integer magnetic quantum numbers m_J with -J ≤ m_J ≤ J. -/
def magneticQuantumNumbers (J : ℕ) : Finset ℤ :=
  Finset.Icc (-(J : ℤ)) (J : ℤ)

/-- Degeneracy of rotational level J, i.e. the number of allowed m_J values. -/
def degeneracy (J : ℕ) : ℕ := (magneticQuantumNumbers J).card

/-- Energy of the state labelled by (J, m_J); all m_J in [-J,J] share `energy J`. -/
noncomputable def stateEnergy (J : ℕ) (_m : ℤ) : ℝ := R.energy J

/-- Electric-dipole selection rule ΔJ = ±1 (for `J, J' : ℕ`). -/
def AllowedDipoleTransition (J J' : ℕ) : Prop :=
  J' = J + 1 ∨ J = J' + 1

/-- Signed wavenumber of a transition J' ← J:
    (E_J' - E_J)/(h c). Positive for absorption J' = J + 1. -/
noncomputable def transitionWavenumberBetween (J J' : ℕ) : ℝ :=
  (R.energy J' - R.energy J) / (R.constants.h * R.constants.cLight)

/-- Absorption-line wavenumber for the ΔJ = +1 transition J → J+1. -/
noncomputable def absorptionWavenumber (J : ℕ) : ℝ :=
  R.transitionWavenumberBetween J (J + 1)

/-! Dimension-tagged quantities for interface and unit conventions. -/

noncomputable def momentOfInertiaQuantity : Quantity momentOfInertiaDimension :=
  ⟨R.momentOfInertia⟩

noncomputable def rotationalConstantQuantity : Quantity Dimension.energy :=
  ⟨R.rotationalConstant⟩

noncomputable def wavenumberConstantQuantity : Quantity Dimension.wavenumber :=
  ⟨R.wavenumberConstant⟩

noncomputable def absorptionWavenumberQuantity (J : ℕ) : Quantity Dimension.wavenumber :=
  ⟨R.absorptionWavenumber J⟩

end RigidRotor

/-- Fixed reference is the J = 0 ground level with E_0 = 0; vacuum wavenumbers in m⁻¹. -/
def rotorQuantityConvention : QuantityConvention :=
  { symbol := "ν̃", unit := "m^-1", reference := "vacuum wavenumber, E_0 = 0" }

end ROTOR


/- ===== Copied from Statements.lean ===== -/
/-
  Main statements and proofs for TH-000200: Rigid Rotor and Rotational
  Energy Spectrum.

  TH-000200 主陈述与证明：约化质量与转动惯量正性、约化 Planck 常量关系、
  转动常量与波数常量、能级公式与相邻能级差、简并度 2J+1、吸收谱线波数与
  等间距、ΔJ = ±1 电偶极选择定则，以及量纲一致性检查。
-/

open ChemLean.Kernel

namespace ROTOR

namespace RigidRotor

variable (R : RigidRotor)

/-- Reduced mass is positive for positive masses. -/
theorem reducedMass_pos : 0 < R.reducedMass := by
  unfold reducedMass
  exact div_pos (mul_pos R.m1_pos R.m2_pos) (add_pos R.m1_pos R.m2_pos)

/-- Moment of inertia I = μ r_e² is positive. -/
theorem momentOfInertia_pos : 0 < R.momentOfInertia := by
  unfold momentOfInertia
  exact mul_pos R.reducedMass_pos (pow_pos R.re_pos 2)

/-- Reduced Planck constant ħ = h/(2π) is positive. -/
theorem hbar_pos : 0 < R.hbar := by
  unfold hbar
  exact div_pos R.constants.h_pos
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

/-- Relation h = 2πħ between Planck and reduced Planck constants. -/
theorem h_eq_two_pi_hbar : R.constants.h = 2 * Real.pi * R.hbar := by
  unfold hbar
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

/-- Rotational constant B = ħ²/(2I) is positive. -/
theorem rotationalConstant_pos : 0 < R.rotationalConstant := by
  unfold rotationalConstant
  exact div_pos (pow_pos R.hbar_pos 2)
    (mul_pos (by norm_num : (0 : ℝ) < 2) R.momentOfInertia_pos)

/-- Wavenumber rotational constant B̃ = B/(hc) is positive. -/
theorem wavenumberConstant_pos : 0 < R.wavenumberConstant := by
  unfold wavenumberConstant
  exact div_pos R.rotationalConstant_pos
    (mul_pos R.constants.h_pos R.constants.cLight_pos)

/-- Ground rotational level has zero energy. -/
theorem energy_zero : R.energy 0 = 0 := by
  unfold energy angularMomentumSquaredEigenvalue
  norm_num

/-- The energy level equals B J(J+1) with B = ħ²/(2I). -/
theorem energy_eq_rotationalConstant_mul (J : ℕ) :
    R.energy J = R.rotationalConstant * (J : ℝ) * ((J : ℝ) + 1) := by
  unfold energy angularMomentumSquaredEigenvalue rotationalConstant
  have hI : R.momentOfInertia ≠ 0 := ne_of_gt R.momentOfInertia_pos
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hI, h2]

/-- Energy-level step: E_{J+1} - E_J = 2B(J+1). -/
theorem energy_step (J : ℕ) :
    R.energy (J + 1) - R.energy J =
      2 * R.rotationalConstant * ((J + 1 : ℕ) : ℝ) := by
  rw [R.energy_eq_rotationalConstant_mul (J + 1),
    R.energy_eq_rotationalConstant_mul J]
  push_cast
  ring

/-- Rotational energies strictly increase with J. -/
theorem energy_succ_gt (J : ℕ) : R.energy J < R.energy (J + 1) := by
  have hstep := R.energy_step J
  have hpos : 0 < 2 * R.rotationalConstant * ((J + 1 : ℕ) : ℝ) := by
    exact mul_pos (mul_pos (by norm_num) R.rotationalConstant_pos)
      (Nat.cast_pos.mpr (Nat.succ_pos J))
  linarith

/-- The full rotational energy spectrum is strictly increasing. -/
theorem energy_strictMono : StrictMono R.energy :=
  strictMono_nat_of_lt_succ R.energy_succ_gt

/-- Membership in the set of magnetic quantum numbers -J ≤ m_J ≤ J. -/
theorem mem_magneticQuantumNumbers_iff (J : ℕ) (m : ℤ) :
    m ∈ magneticQuantumNumbers J ↔ -(J : ℤ) ≤ m ∧ m ≤ (J : ℤ) := by
  unfold magneticQuantumNumbers
  simp

/-- Degeneracy of level J equals 2J+1. -/
theorem degeneracy_eq (J : ℕ) : degeneracy J = 2 * J + 1 := by
  unfold degeneracy magneticQuantumNumbers
  have hle : -(J : ℤ) ≤ (J : ℤ) + 1 := by
    have hJ : (0 : ℤ) ≤ (J : ℤ) := Int.natCast_nonneg J
    linarith
  have h := Int.card_Icc_of_le (a := -(J : ℤ)) (b := (J : ℤ)) hle
  have hR : (J : ℤ) + 1 - (-(J : ℤ)) = ((2 * J + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hR] at h
  exact Nat.cast_injective h

/-- Degeneracy is positive for every level. -/
theorem degeneracy_pos (J : ℕ) : 0 < degeneracy J := by
  rw [degeneracy_eq J]
  exact Nat.succ_pos (2 * J)

/-- Absorption-line wavenumber ν̃_J = 2 B̃ (J+1). -/
theorem absorptionWavenumber_eq (J : ℕ) :
    R.absorptionWavenumber J =
      2 * R.wavenumberConstant * ((J + 1 : ℕ) : ℝ) := by
  unfold absorptionWavenumber transitionWavenumberBetween wavenumberConstant
  rw [R.energy_step J]
  have hh : R.constants.h ≠ 0 := ne_of_gt R.constants.h_pos
  have hc : R.constants.cLight ≠ 0 := ne_of_gt R.constants.cLight_pos
  have hhc : R.constants.h * R.constants.cLight ≠ 0 := mul_ne_zero hh hc
  field_simp [hh, hc, hhc]

/-- The absorption energy gap equals h c times the line wavenumber. -/
theorem absorptionWavenumber_energy (J : ℕ) :
    R.energy (J + 1) - R.energy J =
      R.constants.h * R.constants.cLight * R.absorptionWavenumber J := by
  unfold absorptionWavenumber transitionWavenumberBetween
  have hh : R.constants.h ≠ 0 := ne_of_gt R.constants.h_pos
  have hc : R.constants.cLight ≠ 0 := ne_of_gt R.constants.cLight_pos
  have hhc : R.constants.h * R.constants.cLight ≠ 0 := mul_ne_zero hh hc
  field_simp [hh, hc, hhc]

/-- Absorption wavenumbers are strictly positive. -/
theorem absorptionWavenumber_pos (J : ℕ) : 0 < R.absorptionWavenumber J := by
  rw [R.absorptionWavenumber_eq J]
  exact mul_pos (mul_pos (by norm_num) R.wavenumberConstant_pos)
    (Nat.cast_pos.mpr (Nat.succ_pos J))

/-- Successive absorption lines are separated by exactly 2 B̃. -/
theorem line_spacing (J : ℕ) :
    R.absorptionWavenumber (J + 1) - R.absorptionWavenumber J =
      2 * R.wavenumberConstant := by
  rw [R.absorptionWavenumber_eq (J + 1), R.absorptionWavenumber_eq J]
  push_cast
  ring

/-- Every pair of successive absorption-line gaps equals the same 2 B̃. -/
theorem line_spacing_uniform (J K : ℕ) :
    R.absorptionWavenumber (J + 1) - R.absorptionWavenumber J =
      R.absorptionWavenumber (K + 1) - R.absorptionWavenumber K := by
  rw [R.line_spacing J, R.line_spacing K]

/-- Absorption wavenumbers are strictly increasing with J. -/
theorem absorptionWavenumber_strictMono : StrictMono R.absorptionWavenumber := by
  apply strictMono_nat_of_lt_succ
  intro J
  have h := R.line_spacing J
  have hpos : 0 < 2 * R.wavenumberConstant :=
    mul_pos (by norm_num) R.wavenumberConstant_pos
  linarith

/-- The selection rule ΔJ = ±1 is symmetric under reversing transition direction. -/
theorem allowedDipoleTransition_comm (J J' : ℕ) :
    AllowedDipoleTransition J J' ↔ AllowedDipoleTransition J' J := by
  unfold AllowedDipoleTransition
  constructor <;> intro h
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- The absorption transition J → J+1 satisfies ΔJ = +1. -/
theorem absorptionTransition_allowed (J : ℕ) :
    AllowedDipoleTransition J (J + 1) :=
  Or.inl rfl

/-- For upward transitions J < J', the ΔJ = ±1 rule forces J' = J+1. -/
theorem allowed_absorption_eq_succ {J J' : ℕ} (hgt : J < J')
    (h : AllowedDipoleTransition J J') : J' = J + 1 := by
  rcases h with h | h
  · exact h
  · exfalso
    rw [h] at hgt
    exact Nat.lt_asymm hgt (Nat.lt_succ_self J')

/-- Upward ΔJ = ±1 transitions are exactly the absorption lines J → J+1. -/
theorem absorption_allowed_iff {J J' : ℕ} (hgt : J < J') :
    AllowedDipoleTransition J J' ↔ J' = J + 1 := by
  constructor
  · exact allowed_absorption_eq_succ hgt
  · intro h
    exact Or.inl h

/-- Dimensional consistency: action² / inertia has energy dimension. -/
theorem rotationalConstant_dimension_consistent :
    Dimension.action.pow 2 - momentOfInertiaDimension = Dimension.energy := by
  decide

/-- Dimensional consistency: energy / (action · (length/time)) has wavenumber dimension. -/
theorem wavenumber_dimension_consistent :
    Dimension.energy - (Dimension.action + (Dimension.length - Dimension.time)) =
      Dimension.wavenumber := by
  decide

/-- Bundled main theorem: spectrum, degeneracy, transition wavenumbers and
    uniform line spacing of the linear rigid rotor. -/
theorem spectrum_summary :
    0 < R.rotationalConstant ∧
    0 < R.wavenumberConstant ∧
    (∀ J : ℕ, degeneracy J = 2 * J + 1) ∧
    (∀ J : ℕ, R.energy (J + 1) - R.energy J =
      2 * R.rotationalConstant * ((J + 1 : ℕ) : ℝ)) ∧
    StrictMono R.energy ∧
    (∀ J : ℕ, R.absorptionWavenumber J =
      2 * R.wavenumberConstant * ((J + 1 : ℕ) : ℝ)) ∧
    (∀ J : ℕ, R.absorptionWavenumber (J + 1) - R.absorptionWavenumber J =
      2 * R.wavenumberConstant) := by
  exact ⟨R.rotationalConstant_pos, R.wavenumberConstant_pos, degeneracy_eq,
    R.energy_step, R.energy_strictMono, R.absorptionWavenumber_eq, R.line_spacing⟩

end RigidRotor

end ROTOR


/- ===== Copied from Proofs/Witness.lean ===== -/
/-
  Concrete non-vacuity witnesses for TH-000200: Rigid Rotor and Rotational
  Energy Spectrum.

  TH-000200 具体非平凡见证：构造显式正的物理常量（h = 2π 使 ħ = 1，c = 1）、
  等质量单位间距转子（m₁ = m₂ = 1，r_e = 1），并验证能级、简并度、吸收谱线
  波数与等间距结论的具体数值实例。
-/

open ChemLean.Kernel

namespace ROTOR

/-- Explicit positive physical constants with h = 2π (so ħ = 1) and c = 1. -/
noncomputable def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 2 * Real.pi
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Concrete rigid linear rotor: m₁ = m₂ = 1, r_e = 1, h = 2π, c = 1. -/
noncomputable def witnessRotor : RigidRotor where
  m1 := 1
  m2 := 1
  re := 1
  constants := witnessConstants
  m1_pos := by norm_num
  m2_pos := by norm_num
  re_pos := by norm_num

theorem witness_reducedMass : witnessRotor.reducedMass = 1 / 2 := by
  unfold RigidRotor.reducedMass witnessRotor
  norm_num

theorem witness_momentOfInertia : witnessRotor.momentOfInertia = 1 / 2 := by
  unfold RigidRotor.momentOfInertia
  rw [witness_reducedMass]
  unfold witnessRotor
  norm_num

theorem witness_hbar : witnessRotor.hbar = 1 := by
  unfold RigidRotor.hbar witnessRotor witnessConstants
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

theorem witness_rotationalConstant : witnessRotor.rotationalConstant = 1 := by
  unfold RigidRotor.rotationalConstant
  rw [witness_hbar, witness_momentOfInertia]
  norm_num

theorem witness_wavenumberConstant :
    witnessRotor.wavenumberConstant = 1 / (2 * Real.pi) := by
  unfold RigidRotor.wavenumberConstant
  rw [witness_rotationalConstant]
  unfold witnessRotor witnessConstants
  norm_num

theorem witness_energy_levels :
    witnessRotor.energy 0 = 0 ∧ witnessRotor.energy 1 = 2 ∧
      witnessRotor.energy 2 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RigidRotor.energy_zero]
  · rw [RigidRotor.energy_eq_rotationalConstant_mul witnessRotor 1,
      witness_rotationalConstant]
    norm_num
  · rw [RigidRotor.energy_eq_rotationalConstant_mul witnessRotor 2,
      witness_rotationalConstant]
    norm_num

theorem witness_energy_step :
    witnessRotor.energy 2 - witnessRotor.energy 1 = 4 := by
  rw [RigidRotor.energy_step witnessRotor 1, witness_rotationalConstant]
  norm_num

theorem witness_energy_lt : witnessRotor.energy 0 < witnessRotor.energy 1 := by
  rw [witness_energy_levels.1, witness_energy_levels.2.1]
  norm_num

theorem witness_degeneracy : RigidRotor.degeneracy 2 = 5 := by
  rw [RigidRotor.degeneracy_eq 2]

theorem witness_absorption_zero :
    witnessRotor.absorptionWavenumber 0 = 1 / Real.pi := by
  rw [RigidRotor.absorptionWavenumber_eq witnessRotor 0,
    witness_wavenumberConstant]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem witness_line_spacing :
    witnessRotor.absorptionWavenumber 1 - witnessRotor.absorptionWavenumber 0 =
      1 / Real.pi := by
  rw [RigidRotor.line_spacing witnessRotor 0, witness_wavenumberConstant]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

theorem witness_absorption_allowed :
    RigidRotor.AllowedDipoleTransition 0 1 :=
  RigidRotor.absorptionTransition_allowed 0

theorem witness_spectrum_facts :
    0 < witnessRotor.rotationalConstant ∧
    0 < witnessRotor.wavenumberConstant ∧
    RigidRotor.degeneracy 1 = 3 ∧
    witnessRotor.energy 1 - witnessRotor.energy 0 = 2 ∧
    witnessRotor.absorptionWavenumber 0 = 1 / Real.pi ∧
    witnessRotor.absorptionWavenumber 1 - witnessRotor.absorptionWavenumber 0 =
      1 / Real.pi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_rotationalConstant]
    norm_num
  · rw [witness_wavenumberConstant]
    positivity
  · rw [RigidRotor.degeneracy_eq 1]
  · rw [RigidRotor.energy_step witnessRotor 0, witness_rotationalConstant]
    norm_num
  · exact witness_absorption_zero
  · exact witness_line_spacing

end ROTOR


/- ===== Copied from Proofs.lean ===== -/
/-!
# Proof entry point for TH-000200

Main proofs are in `Statements.lean`; concrete non-vacuity witnesses for a
unit-spacing equal-mass rotor are in `Proofs/Witness.lean`.

TH-000200 的主证明位于 `Statements.lean`；等质量单位间距转子的具体非平凡
见证位于 `Proofs/Witness.lean`。
-/


/- ===== Copied from Theory.lean ===== -/
/-
  Entry module for TH-000200: Rigid Rotor and Rotational Energy Spectrum (v1).

  刚性转子与转动能谱（TH-000200）入口模块。

  Main results:
  * `ROTOR.RigidRotor.energy_step`:
      E_{J+1} - E_J = 2B(J+1) for B = ħ²/(2I).
  * `ROTOR.RigidRotor.energy_strictMono`:
      the rotational energy spectrum is strictly increasing in J.
  * `ROTOR.RigidRotor.degeneracy_eq`:
      the level J has 2J+1 magnetic substates m_J = -J,...,J.
  * `ROTOR.RigidRotor.absorptionWavenumber_eq`:
      the J → J+1 absorption line has wavenumber ν̃_J = 2 B̃ (J+1).
  * `ROTOR.RigidRotor.line_spacing` and `ROTOR.RigidRotor.line_spacing_uniform`:
      successive absorption lines are separated by 2 B̃.
  * `ROTOR.RigidRotor.absorption_allowed_iff`:
      under the ΔJ = ±1 electric-dipole rule, upward allowed transitions are
      exactly J → J+1.
  * `ROTOR.RigidRotor.spectrum_summary`:
      bundled main theorem combining positivity of B and B̃, level degeneracy,
      energy-step formula, strict monotonicity, transition wavenumber and
      uniform line spacing.
-/
