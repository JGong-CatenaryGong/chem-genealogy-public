import Statements
import Mathlib.Analysis.Matrix.Hermitian
open scoped InnerProductSpace Matrix ComplexOrder
namespace LEIG
noncomputable section

def wc : ChemLean.Kernel.PhysicalConstants where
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
  h_pos := by positivity
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

lemma hbar_wc : hbar wc = 1 := by
  unfold hbar wc
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

def s : ℂ := (Real.sqrt 2 / 2 : ℝ)

lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℂ))^2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma s_sq : s * s = (1/2 : ℂ) := by
  unfold s
  rw [← Complex.ofReal_mul]
  have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1/2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h]
  norm_num

abbrev H3 := EuclideanSpace ℂ (Fin 3)
abbrev B3 := EuclideanSpace.basisFun (Fin 3) ℂ

def Mx : Matrix (Fin 3) (Fin 3) ℂ := !![0, s, 0; s, 0, s; 0, s, 0]
def My : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I * s, 0; Complex.I * s, 0, -Complex.I * s; 0, Complex.I * s, 0]
def Mz : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]

lemma Mz_herm : Mz.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mz]

lemma Mx_herm : Mx.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mx, s, Complex.conj_ofReal]

lemma My_herm : My.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [My, s, Complex.conj_ofReal, Complex.conj_I]

#check Matrix.toLin_mul
#check Matrix.isSymmetric_toLin_iff



lemma Mx_mul_My_sub : Mx * My - My * Mx = Complex.I • Mz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mx, My, Mz, Fin.sum_univ_three]
  all_goals
    ring_nf
    try rw [pow_two, s_sq]
    try rw [Complex.I_sq]
    try ring

def Lx : H3 →ₗ[ℂ] H3 := Matrix.toLin B3.toBasis B3.toBasis Mx
def Ly : H3 →ₗ[ℂ] H3 := Matrix.toLin B3.toBasis B3.toBasis My
def Lz : H3 →ₗ[ℂ] H3 := Matrix.toLin B3.toBasis B3.toBasis Mz

lemma Lx_symm : Lx.IsSymmetric := (Matrix.isSymmetric_toLin_iff B3).mpr Mx_herm
lemma Ly_symm : Ly.IsSymmetric := (Matrix.isSymmetric_toLin_iff B3).mpr My_herm
lemma Lz_symm : Lz.IsSymmetric := (Matrix.isSymmetric_toLin_iff B3).mpr Mz_herm

lemma toLin_mul_Mx_My : Lx * Ly = Matrix.toLin B3.toBasis B3.toBasis (Mx * My) := by
  unfold Lx Ly
  rw [Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := Mx) (B := My)]
  rfl

lemma toLin_mul_My_Mx : Ly * Lx = Matrix.toLin B3.toBasis B3.toBasis (My * Mx) := by
  unfold Lx Ly
  rw [Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := My) (B := Mx)]
  rfl

def witnessAngularMomentum : AngularMomentum (H := H3) wc where
  Lx := Lx
  Ly := Ly
  Lz := Lz
  symmetric_x := Lx_symm
  symmetric_y := Ly_symm
  symmetric_z := Lz_symm
  comm_xy := by
    rw [hbar_wc, one_smul]
    calc
      Lx * Ly - Ly * Lx
          = Matrix.toLin B3.toBasis B3.toBasis (Mx * My)
              - Matrix.toLin B3.toBasis B3.toBasis (My * Mx) := by
            rw [toLin_mul_Mx_My, toLin_mul_My_Mx]
      _ = Matrix.toLin B3.toBasis B3.toBasis (Mx * My - My * Mx) := by
            rw [map_sub]
      _ = Matrix.toLin B3.toBasis B3.toBasis (Complex.I • Mz) := by rw [Mx_mul_My_sub]
      _ = Complex.I • Matrix.toLin B3.toBasis B3.toBasis Mz := by rw [map_smul]
      _ = Complex.I • Lz := rfl
  comm_yz := by
    rw [hbar_wc, one_smul]
    -- cyclic permutation: My * Mz - Mz * My = I • Mx
    have hmat : My * Mz - Mz * My = Complex.I • Mx := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mx, My, Mz, Fin.sum_univ_three]
      all_goals
        ring_nf
        try rw [pow_two, s_sq]
        try rw [Complex.I_sq]
        try ring
    calc
      Ly * Lz - Lz * Ly
          = Matrix.toLin B3.toBasis B3.toBasis (My * Mz)
              - Matrix.toLin B3.toBasis B3.toBasis (Mz * My) := by
            unfold Ly Lz
            rw [Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := My) (B := Mz),
                Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := Mz) (B := My)]
            rfl
      _ = Matrix.toLin B3.toBasis B3.toBasis (My * Mz - Mz * My) := by rw [map_sub]
      _ = Matrix.toLin B3.toBasis B3.toBasis (Complex.I • Mx) := by rw [hmat]
      _ = Complex.I • Matrix.toLin B3.toBasis B3.toBasis Mx := by rw [map_smul]
      _ = Complex.I • Lx := rfl
  comm_zx := by
    rw [hbar_wc, one_smul]
    have hmat : Mz * Mx - Mx * Mz = Complex.I • My := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mx, My, Mz, Fin.sum_univ_three]
      all_goals
        ring_nf
        try rw [pow_two, s_sq]
        try rw [Complex.I_sq]
        try ring
    calc
      Lz * Lx - Lx * Lz
          = Matrix.toLin B3.toBasis B3.toBasis (Mz * Mx)
              - Matrix.toLin B3.toBasis B3.toBasis (Mx * Mz) := by
            unfold Lx Lz
            rw [Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := Mz) (B := Mx),
                Matrix.toLin_mul (v₁ := B3.toBasis) (v₂ := B3.toBasis) (v₃ := B3.toBasis) (A := Mx) (B := Mz)]
            rfl
      _ = Matrix.toLin B3.toBasis B3.toBasis (Mz * Mx - Mx * Mz) := by rw [map_sub]
      _ = Matrix.toLin B3.toBasis B3.toBasis (Complex.I • My) := by rw [hmat]
      _ = Complex.I • Matrix.toLin B3.toBasis B3.toBasis My := by rw [map_smul]
      _ = Complex.I • Ly := rfl


lemma Lx_e0 : Lx (B3.toBasis 0) = s • B3.toBasis 1 := by
  unfold Lx Mx
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma Ly_e0 : Ly (B3.toBasis 0) = (Complex.I * s) • B3.toBasis 1 := by
  unfold Ly My
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma Lx_e2 : Lx (B3.toBasis 2) = s • B3.toBasis 1 := by
  unfold Lx Mx
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma Ly_e2 : Ly (B3.toBasis 2) = (-Complex.I * s) • B3.toBasis 1 := by
  unfold Ly My
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma Lz_e0 : Lz (B3.toBasis 0) = B3.toBasis 0 := by
  unfold Lz Mz
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma Lz_e2 : Lz (B3.toBasis 2) = - B3.toBasis 2 := by
  unfold Lz Mz
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three]

lemma witness_Lplus_e0 : witnessAngularMomentum.Lplus (B3.toBasis 0) = 0 := by
  change (Lx + Complex.I • Ly) (B3.toBasis 0) = 0
  rw [LinearMap.add_apply, LinearMap.smul_apply, Lx_e0, Ly_e0, smul_smul]
  have h : Complex.I * (Complex.I * s) = -s := by
    calc
      Complex.I * (Complex.I * s) = (Complex.I * Complex.I) * s := by ring
      _ = (-1) * s := by rw [Complex.I_mul_I]
      _ = -s := by ring
  rw [h]
  simp

lemma witness_Lminus_e2 : witnessAngularMomentum.Lminus (B3.toBasis 2) = 0 := by
  change (Lx - Complex.I • Ly) (B3.toBasis 2) = 0
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Lx_e2, Ly_e2, smul_smul]
  have h : Complex.I * (-Complex.I * s) = s := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h]
  simp

lemma witness_Lz_e0 : witnessAngularMomentum.Lz (B3.toBasis 0) = B3.toBasis 0 := by
  change Lz (B3.toBasis 0) = B3.toBasis 0
  exact Lz_e0

lemma witness_Lz_e2 : witnessAngularMomentum.Lz (B3.toBasis 2) = - B3.toBasis 2 := by
  change Lz (B3.toBasis 2) = - B3.toBasis 2
  exact Lz_e2

lemma witness_L2_e0 : witnessAngularMomentum.L2 (B3.toBasis 0) = 2 • B3.toBasis 0 := by
  have h := congrArg (fun T : H3 →ₗ[ℂ] H3 => T (B3.toBasis 0))
    (AngularMomentum.L2_eq_Lminus_Lplus witnessAngularMomentum)
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [witness_Lplus_e0, map_zero, witness_Lz_e0, witness_Lz_e0, hbar_wc]
  module

lemma witness_L2_e2 : witnessAngularMomentum.L2 (B3.toBasis 2) = 2 • B3.toBasis 2 := by
  have h := congrArg (fun T : H3 →ₗ[ℂ] H3 => T (B3.toBasis 2))
    (AngularMomentum.L2_eq_Lplus_Lminus witnessAngularMomentum)
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [witness_Lminus_e2, map_zero, witness_Lz_e2]
  rw [map_neg, witness_Lz_e2, hbar_wc]
  module

lemma basis0_ne_zero : B3.toBasis 0 ≠ (0 : H3) := by
  intro h
  exact B3.toBasis.ne_zero 0 h

lemma basis2_ne_zero : B3.toBasis 2 ≠ (0 : H3) := by
  intro h
  exact B3.toBasis.ne_zero 2 h

def witnessJoint : AngularMomentum.JointEigenvector witnessAngularMomentum 1 1 where
  vec := B3.toBasis 0
  ne_zero := basis0_ne_zero
  L2_eigen := by
    rw [witness_L2_e0, hbar_wc]
    norm_num
    module
  Lz_eigen := by
    rw [witness_Lz_e0, hbar_wc]
    norm_num

def witnessLowest : AngularMomentum.LowestWeight witnessAngularMomentum 1 where
  vec := B3.toBasis 2
  ne_zero := basis2_ne_zero
  L2_eigen := by
    rw [witness_L2_e2, hbar_wc]
    norm_num
    module
  Lz_eigen := by
    rw [witness_Lz_e2, hbar_wc]
    norm_num
  Lminus_zero := witness_Lminus_e2

theorem witness_quantization :
    (-(1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1) ∧
    (witnessAngularMomentum.Lplus witnessJoint.vec = 0 ↔ (1 : ℤ) = 1) ∧
    (witnessAngularMomentum.Lminus witnessJoint.vec = 0 ↔ (1 : ℤ) = -(1 : ℤ)) :=
  AngularMomentum.orbital_angular_momentum_quantization witnessAngularMomentum witnessJoint

theorem witness_multiplet_dimension :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin 3 =>
        AngularMomentum.ladderVec witnessAngularMomentum witnessLowest.vec (i : ℕ)))) = 3 := by
  simpa using AngularMomentum.multiplet_dimension witnessAngularMomentum witnessLowest

end
end LEIG
