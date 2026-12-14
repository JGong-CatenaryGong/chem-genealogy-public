import Statements

/-!
# Concrete witness for TH-000188

The witness fixes a positive Faraday constant and unit model parameters
(`n = A = c_b = D = 1`, `F = 1`) and evaluates the Cottrell current and charge
laws, providing an explicit non-vacuity check for the main theorem.
-/

namespace COTTRELL

open Real MeasureTheory Filter Set
open scoped Interval Topology

noncomputable section

def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

def witnessModel : CottrellModel where
  constants := witnessConstants
  n := 1
  n_pos := by norm_num
  A := 1
  A_pos := by norm_num
  cb := 1
  cb_pos := by norm_num
  D := 1
  D_pos := by norm_num

theorem witness_current_at_one :
    witnessModel.current 1 = 1 / Real.sqrt Real.pi := by
  rw [current_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num

theorem witness_current_mul_sqrt_time :
    witnessModel.current 1 * Real.sqrt 1 = 1 / Real.sqrt Real.pi := by
  rw [current_mul_sqrt_time witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold CottrellModel.constantK witnessModel witnessConstants
  norm_num

theorem witness_charge_at_one :
    witnessModel.charge 1 = 2 / Real.sqrt Real.pi := by
  rw [charge_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num
  rw [div_eq_mul_inv]

theorem witness_surface_zero :
    witnessModel.profile 0 1 = 0 := by
  exact profile_surface_zero witnessModel (by norm_num : (0 : ℝ) < 1)

theorem witness_current_decay :
    witnessModel.current 4 < witnessModel.current 1 := by
  rw [current_formula witnessModel (by norm_num : (0 : ℝ) < 4),
    current_formula witnessModel (by norm_num : (0 : ℝ) < 1)]
  unfold witnessModel witnessConstants
  norm_num
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr hsqrt
  nlinarith

theorem witness_bundle :
    witnessModel.profile 0 1 = 0 ∧
    witnessModel.current 1 = 1 / Real.sqrt Real.pi ∧
    witnessModel.charge 1 = 2 / Real.sqrt Real.pi ∧
    witnessModel.current 4 < witnessModel.current 1 :=
  ⟨witness_surface_zero, witness_current_at_one, witness_charge_at_one,
    witness_current_decay⟩

end

end COTTRELL
