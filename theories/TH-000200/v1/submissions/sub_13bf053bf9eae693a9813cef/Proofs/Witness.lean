/-
  Concrete non-vacuity witnesses for TH-000200: Rigid Rotor and Rotational
  Energy Spectrum.

  TH-000200 具体非平凡见证：构造显式正的物理常量（h = 2π 使 ħ = 1，c = 1）、
  等质量单位间距转子（m₁ = m₂ = 1，r_e = 1），并验证能级、简并度、吸收谱线
  波数与等间距结论的具体数值实例。
-/
import Statements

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
