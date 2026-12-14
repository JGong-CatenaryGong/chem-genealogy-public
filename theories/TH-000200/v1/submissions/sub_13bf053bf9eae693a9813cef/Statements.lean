/-
  Main statements and proofs for TH-000200: Rigid Rotor and Rotational
  Energy Spectrum.

  TH-000200 主陈述与证明：约化质量与转动惯量正性、约化 Planck 常量关系、
  转动常量与波数常量、能级公式与相邻能级差、简并度 2J+1、吸收谱线波数与
  等间距、ΔJ = ±1 电偶极选择定则，以及量纲一致性检查。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Monotone.Basic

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
