/-
  Interface copy for relation analysis.
  theory_no: TH-000014
  version: 3
  submission_id: sub_3c1e58e87f44abad20e9e9b2
  Declaration names and signatures are preserved from the accepted source.
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


namespace BIND

open ChemLean.Kernel

noncomputable def dissociationConstant (rates : PreEquilibriumApprox) : ℝ :=
  rates.kReverse / rates.kForward

noncomputable def fractionalOccupancy (Kd ligand : ℝ) : ℝ :=
  ligand / (Kd + ligand)

end BIND

namespace BIND

open ChemLean.Kernel

theorem dissociationConstant_pos (rates : PreEquilibriumApprox) :
    0 < dissociationConstant rates :=
  div_pos rates.kReverse_pos rates.kForward_pos

theorem dissociationConstant_mul_K_eq (rates : PreEquilibriumApprox) :
    dissociationConstant rates * rates.K_eq = 1 := by
  have hForward : rates.kForward ≠ 0 := ne_of_gt rates.kForward_pos
  have hReverse : rates.kReverse ≠ 0 := ne_of_gt rates.kReverse_pos
  unfold dissociationConstant PreEquilibriumApprox.K_eq
  field_simp [hForward, hReverse]

theorem fractionalOccupancy_nonneg {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) : 0 ≤ fractionalOccupancy Kd ligand :=
  div_nonneg hligand (le_of_lt (add_pos_of_pos_of_nonneg hKd hligand))

theorem fractionalOccupancy_lt_one {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) : fractionalOccupancy Kd ligand < 1 := by
  unfold fractionalOccupancy
  rw [div_lt_one (add_pos_of_pos_of_nonneg hKd hligand)]
  linarith

theorem fractionalOccupancy_half {Kd : ℝ} (hKd : 0 < Kd) :
    fractionalOccupancy Kd Kd = 1 / 2 := by
  unfold fractionalOccupancy
  have hden : Kd + Kd ≠ 0 := by positivity
  field_simp [hKd.ne', hden]
  ring

theorem equilibrium_occupancy
    (rates : PreEquilibriumApprox)
    (ligand totalReceptor freeReceptor complex : ℝ)
    (hligand : 0 ≤ ligand)
    (htotal : 0 < totalReceptor)
    (hreceptor : 0 ≤ freeReceptor)
    (hcomplex : 0 ≤ complex)
    (hconservation : totalReceptor = freeReceptor + complex)
    (hbalance : rates.kForward * ligand * freeReceptor = rates.kReverse * complex) :
    complex / totalReceptor =
      fractionalOccupancy (dissociationConstant rates) ligand := by
  have hForward : rates.kForward ≠ 0 := ne_of_gt rates.kForward_pos
  have hReverse : rates.kReverse ≠ 0 := ne_of_gt rates.kReverse_pos
  have hKd : 0 < dissociationConstant rates := dissociationConstant_pos rates
  have hden : 0 < dissociationConstant rates + ligand :=
    add_pos_of_pos_of_nonneg hKd hligand
  have hreceptor_pos : 0 < freeReceptor := by
    by_contra hnot
    have hreceptor_zero : freeReceptor = 0 :=
      le_antisymm (le_of_not_gt hnot) hreceptor
    have hcomplex_zero : complex = 0 := by
      have hz : rates.kReverse * complex = 0 := by
        simpa [hreceptor_zero] using hbalance.symm
      exact (mul_eq_zero.mp hz).resolve_left hReverse
    have htotal_zero : totalReceptor = 0 := by
      linarith [hconservation]
    exact (ne_of_gt htotal) htotal_zero
  have hsum : 0 < freeReceptor + complex :=
    add_pos_of_pos_of_nonneg hreceptor_pos hcomplex
  have hdenRaw : 0 < rates.kReverse / rates.kForward + ligand := by
    simpa [dissociationConstant] using hden
  unfold fractionalOccupancy dissociationConstant
  rw [hconservation]
  apply (div_eq_div_iff hsum.ne' hdenRaw.ne').2
  field_simp [hForward, hReverse]
  nlinarith [hbalance]

end BIND

namespace BIND

open ChemLean.Kernel

theorem equilibrium_occupancy_numeric :
    (2 : ℝ) / 3 = fractionalOccupancy 1 2 := by
  let rates : PreEquilibriumApprox := {
    kForward := 2
    kForward_pos := by norm_num
    kReverse := 2
    kReverse_pos := by norm_num
  }
  have h := equilibrium_occupancy rates 2 3 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [rates])
  simpa [rates, dissociationConstant, fractionalOccupancy] using h

end BIND