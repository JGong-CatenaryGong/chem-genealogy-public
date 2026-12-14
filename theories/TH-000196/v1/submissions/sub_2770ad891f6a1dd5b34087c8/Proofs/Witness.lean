/-
  Concrete non-vacuity witness for TH-000196.

  The witness sets all fields of the kernel `PhysicalConstants` to `1`
  (so `hbar = 1 / (2 pi) > 0`) and evaluates the algebra and eigenspace
  statements at the coordinate unit vectors `unitZ` and `unitX`.
-/

import Statements

open Matrix Complex

namespace SPINHALF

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

def unitZ : RealUnitVector where
  x := 0
  y := 0
  z := 1
  norm_sq := by norm_num

def unitX : RealUnitVector where
  x := 1
  y := 0
  z := 0
  norm_sq := by norm_num

theorem nDotSigma_unitZ : nDotSigma unitZ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nDotSigma, unitZ, sigmaX, sigmaY, sigmaZ]

theorem witness_commutator_xy :
    commutator sigmaX sigmaY = (2 * I) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutator, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem witness_bundle :
    0 < hbar witnessConstants ∧
    commutator sigmaX sigmaY = (2 * I) • sigmaZ ∧
    nDotSigma unitZ = sigmaZ ∧
    spin witnessConstants .z *ᵥ spinUp =
      ((hbar witnessConstants : ℂ) / 2) • spinUp ∧
    spin witnessConstants .z *ᵥ spinDown =
      (-((hbar witnessConstants : ℂ) / 2)) • spinDown ∧
    Module.finrank ℂ
      (matrixEigenspace (spin witnessConstants .z)
        ((hbar witnessConstants : ℂ) / 2)) = 1 ∧
    Module.finrank ℂ
      (matrixEigenspace (spin witnessConstants .z)
        (-((hbar witnessConstants : ℂ) / 2))) = 1 := by
  refine ⟨hbar_pos witnessConstants, witness_commutator_xy, nDotSigma_unitZ,
    spinZ_mulVec_up witnessConstants, spinZ_mulVec_down witnessConstants, ?_, ?_⟩
  · exact spinZ_eigenspace_up_finrank witnessConstants
  · exact spinZ_eigenspace_down_finrank witnessConstants

end

end SPINHALF
