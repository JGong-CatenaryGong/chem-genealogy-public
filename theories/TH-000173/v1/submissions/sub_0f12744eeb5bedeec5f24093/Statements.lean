import Definitions

/-!
# Orbital angular momentum: algebraic statements and proofs (TH-000173)

This file proves the commutation relations, ladder identities, norm positivity,
eigenvalue bounds, ladder termination, and the finite-dimensional multiplet
dimension for the abstract spinless orbital angular momentum model.
-/

open scoped InnerProductSpace ComplexOrder ComplexInnerProductSpace

namespace LEIG
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace AngularMomentum

lemma comm_xy_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lx (A.Ly v) = A.Ly (A.Lx v) + cCoeff C • A.Lz v := by
  have h := congrArg (fun T : H →ₗ[ℂ] H => T v) A.comm_xy
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [← Complex.coe_smul (hbar C) (A.Lz v), ← smul_assoc] at h
  rw [show Complex.I • (hbar C : ℂ) = cCoeff C by rfl] at h
  rw [sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

lemma comm_yz_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Ly (A.Lz v) = A.Lz (A.Ly v) + cCoeff C • A.Lx v := by
  have h := congrArg (fun T : H →ₗ[ℂ] H => T v) A.comm_yz
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [← Complex.coe_smul (hbar C) (A.Lx v), ← smul_assoc] at h
  rw [show Complex.I • (hbar C : ℂ) = cCoeff C by rfl] at h
  rw [sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

lemma comm_zx_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lz (A.Lx v) = A.Lx (A.Lz v) + cCoeff C • A.Ly v := by
  have h := congrArg (fun T : H →ₗ[ℂ] H => T v) A.comm_zx
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [← Complex.coe_smul (hbar C) (A.Ly v), ← smul_assoc] at h
  rw [show Complex.I • (hbar C : ℂ) = cCoeff C by rfl] at h
  rw [sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

lemma cCoeff_eq (C : ChemLean.Kernel.PhysicalConstants) :
    cCoeff C = (hbar C : ℂ) * Complex.I := by
  unfold cCoeff
  ring

lemma I_mul_cCoeff (C : ChemLean.Kernel.PhysicalConstants) :
    Complex.I * cCoeff C = - (hbar C : ℂ) := by
  unfold cCoeff
  calc
    Complex.I * (Complex.I * (hbar C : ℂ)) = (Complex.I * Complex.I) * (hbar C : ℂ) := by ring
    _ = -1 * (hbar C : ℂ) := by rw [Complex.I_mul_I]
    _ = - (hbar C : ℂ) := by ring

lemma I_mul_hbar_mul_I (C : ChemLean.Kernel.PhysicalConstants) :
    Complex.I * ((hbar C : ℂ) * Complex.I) = - (hbar C : ℂ) := by
  calc
    Complex.I * ((hbar C : ℂ) * Complex.I) = (Complex.I * Complex.I) * (hbar C : ℂ) := by ring
    _ = -1 * (hbar C : ℂ) := by rw [Complex.I_mul_I]
    _ = - (hbar C : ℂ) := by ring

lemma hbar_mul_I_mul_I (C : ChemLean.Kernel.PhysicalConstants) :
    ((hbar C : ℂ) * Complex.I) * Complex.I = - (hbar C : ℂ) := by
  calc
    ((hbar C : ℂ) * Complex.I) * Complex.I = (Complex.I * Complex.I) * (hbar C : ℂ) := by ring
    _ = -1 * (hbar C : ℂ) := by rw [Complex.I_mul_I]
    _ = - (hbar C : ℂ) := by ring

lemma cCoeff_sq (C : ChemLean.Kernel.PhysicalConstants) :
    cCoeff C * cCoeff C = - (hbar C : ℂ)^2 := by
  unfold cCoeff
  calc
    Complex.I * (hbar C : ℂ) * (Complex.I * (hbar C : ℂ))
        = (Complex.I * Complex.I) * ((hbar C : ℂ) * (hbar C : ℂ)) := by ring
    _ = -1 * ((hbar C : ℂ) * (hbar C : ℂ)) := by rw [Complex.I_mul_I]
    _ = - (hbar C : ℂ)^2 := by ring

lemma Lminus_mul_Lplus_apply (A : AngularMomentum (H := H) C) (v : H) :
    (A.Lminus * A.Lplus) v = A.Lx (A.Lx v) + A.Ly (A.Ly v) - (hbar C : ℂ) • A.Lz v := by
  simp only [Module.End.mul_apply, Lminus, Lplus, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  rw [show A.Lx (A.Ly v) = A.Ly (A.Lx v) + cCoeff C • A.Lz v from comm_xy_apply A v]
  simp only [smul_add, smul_sub, smul_smul, I_mul_cCoeff, Complex.I_mul_I, one_smul,
    neg_smul, neg_one_smul]
  module

lemma Lplus_mul_Lminus_apply (A : AngularMomentum (H := H) C) (v : H) :
    (A.Lplus * A.Lminus) v = A.Lx (A.Lx v) + A.Ly (A.Ly v) + (hbar C : ℂ) • A.Lz v := by
  simp only [Module.End.mul_apply, Lminus, Lplus, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  rw [show A.Lx (A.Ly v) = A.Ly (A.Lx v) + cCoeff C • A.Lz v from comm_xy_apply A v]
  simp only [smul_add, smul_sub, smul_smul, I_mul_cCoeff, Complex.I_mul_I, one_smul,
    neg_smul, neg_one_smul]
  module

lemma Lz_Ly_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lz (A.Ly v) = A.Ly (A.Lz v) - cCoeff C • A.Lx v := by
  exact eq_sub_iff_add_eq.mpr (comm_yz_apply A v).symm

lemma Lz_Lplus_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lz (A.Lplus v) = A.Lplus (A.Lz v) + (hbar C : ℂ) • A.Lplus v := by
  simp only [Lplus, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [comm_zx_apply A v]
  rw [show A.Lz (A.Ly v) = A.Ly (A.Lz v) - cCoeff C • A.Lx v from Lz_Ly_apply A v]
  have hIsq : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  simp only [smul_add, smul_sub, smul_smul, cCoeff_eq, I_mul_cCoeff, I_mul_hbar_mul_I, hbar_mul_I_mul_I, hIsq,
    one_smul, neg_smul, neg_one_smul]
  module

lemma Lz_Lminus_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lz (A.Lminus v) = A.Lminus (A.Lz v) - (hbar C : ℂ) • A.Lminus v := by
  simp only [Lminus, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [comm_zx_apply A v]
  rw [show A.Lz (A.Ly v) = A.Ly (A.Lz v) - cCoeff C • A.Lx v from Lz_Ly_apply A v]
  have hIsq : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  simp only [smul_add, smul_sub, smul_smul, cCoeff_eq, I_mul_cCoeff, I_mul_hbar_mul_I, hbar_mul_I_mul_I, hIsq,
    one_smul, neg_smul, neg_one_smul]
  module

lemma L2_apply_eq_Lminus_Lplus (A : AngularMomentum (H := H) C) (v : H) :
    A.L2 v = (A.Lminus * A.Lplus) v + A.Lz (A.Lz v) + (hbar C : ℂ) • A.Lz v := by
  rw [Lminus_mul_Lplus_apply A v]
  simp only [L2, Module.End.mul_apply, LinearMap.add_apply]
  module

lemma L2_eq_Lminus_Lplus (A : AngularMomentum (H := H) C) :
    A.L2 = A.Lminus * A.Lplus + A.Lz * A.Lz + (hbar C : ℂ) • A.Lz := by
  ext v
  exact L2_apply_eq_Lminus_Lplus A v

lemma L2_apply_eq_Lplus_Lminus (A : AngularMomentum (H := H) C) (v : H) :
    A.L2 v = (A.Lplus * A.Lminus) v + A.Lz (A.Lz v) - (hbar C : ℂ) • A.Lz v := by
  rw [Lplus_mul_Lminus_apply A v]
  simp only [L2, Module.End.mul_apply, LinearMap.add_apply]
  module

lemma L2_eq_Lplus_Lminus (A : AngularMomentum (H := H) C) :
    A.L2 = A.Lplus * A.Lminus + A.Lz * A.Lz - (hbar C : ℂ) • A.Lz := by
  ext v
  exact L2_apply_eq_Lplus_Lminus A v

lemma Lz_Lminus_Lplus_apply (A : AngularMomentum (H := H) C) (v : H) :
    A.Lz ((A.Lminus * A.Lplus) v) = (A.Lminus * A.Lplus) (A.Lz v) := by
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [Lz_Lminus_apply]
  rw [Lz_Lplus_apply]
  simp only [map_add, map_smul, smul_sub]
  module

lemma L2_comm_Lz (A : AngularMomentum (H := H) C) :
    A.L2 * A.Lz = A.Lz * A.L2 := by
  ext v
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [L2_apply_eq_Lminus_Lplus, L2_apply_eq_Lminus_Lplus]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [Lz_Lminus_Lplus_apply]

lemma inner_Lplus_eq (A : AngularMomentum (H := H) C) (x y : H) :
    ⟪A.Lplus x, y⟫ = ⟪x, A.Lminus y⟫ := by
  simp only [Lplus, Lminus, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]
  rw [A.symmetric_x x y, A.symmetric_y x y]
  simp [Complex.conj_I]
  ring

lemma inner_Lplus_self (A : AngularMomentum (H := H) C) (v : H) :
    ⟪A.Lplus v, A.Lplus v⟫ = ⟪v, (A.Lminus * A.Lplus) v⟫ := by
  rw [inner_Lplus_eq]
  rfl

lemma norm_sq_Lplus (A : AngularMomentum (H := H) C) (v : H) :
    ‖A.Lplus v‖^2 = Complex.re ⟪v, (A.Lminus * A.Lplus) v⟫ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) (A.Lplus v)]
  rw [inner_Lplus_self]
  rfl

lemma Lminus_Lplus_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    (A.Lminus * A.Lplus) v =
      (((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) + 1)) * ((hbar C : ℂ))^2) • v := by
  have h := L2_apply_eq_Lminus_Lplus A v
  rw [hL2, hLz] at h
  rw [map_smul, hLz, smul_smul, smul_smul] at h
  let a : ℂ := ((m : ℂ) * (m : ℂ)) * ((hbar C : ℂ))^2
  let b : ℂ := (hbar C : ℂ) * ((m : ℂ) * (hbar C : ℂ))
  have ha : ((m : ℂ) * (hbar C : ℂ)) * ((m : ℂ) * (hbar C : ℂ)) = a := by
    simp only [a]; ring
  have hb : (hbar C : ℂ) * ((m : ℂ) * (hbar C : ℂ)) = b := rfl
  rw [ha, hb] at h
  calc
    (A.Lminus * A.Lplus) v
        = ((A.Lminus * A.Lplus) v + a • v + b • v) - a • v - b • v := by module
    _ = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v - a • v - b • v := by rw [← h]
    _ = (((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) + 1)) * ((hbar C : ℂ))^2) • v := by
      simp only [a, b]
      module

lemma Lplus_Lminus_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    (A.Lplus * A.Lminus) v =
      (((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) - 1)) * ((hbar C : ℂ))^2) • v := by
  have h := L2_apply_eq_Lplus_Lminus A v
  rw [hL2, hLz] at h
  rw [map_smul, hLz, smul_smul, smul_smul] at h
  let a : ℂ := ((m : ℂ) * (m : ℂ)) * ((hbar C : ℂ))^2
  let b : ℂ := (hbar C : ℂ) * ((m : ℂ) * (hbar C : ℂ))
  have ha : ((m : ℂ) * (hbar C : ℂ)) * ((m : ℂ) * (hbar C : ℂ)) = a := by
    simp only [a]; ring
  have hb : (hbar C : ℂ) * ((m : ℂ) * (hbar C : ℂ)) = b := rfl
  rw [ha, hb] at h
  calc
    (A.Lplus * A.Lminus) v
        = ((A.Lplus * A.Lminus) v + a • v - b • v) - a • v + b • v := by module
    _ = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v - a • v + b • v := by rw [← h]
    _ = (((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) - 1)) * ((hbar C : ℂ))^2) • v := by
      simp only [a, b]
      module

lemma coeffPlus_complex (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) :
    ((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) + 1)) * ((hbar C : ℂ))^2
      = (coeffPlus C l m : ℂ) := by
  simp only [coeffPlus]
  push_cast
  ring

lemma coeffMinus_complex (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) :
    ((l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) - 1)) * ((hbar C : ℂ))^2
      = (coeffMinus C l m : ℂ) := by
  simp only [coeffMinus]
  push_cast
  ring

lemma norm_sq_Lplus_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    ‖A.Lplus v‖^2 = coeffPlus C l m * ‖v‖^2 := by
  rw [norm_sq_Lplus]
  rw [Lminus_Lplus_of_joint A hL2 hLz]
  rw [coeffPlus_complex]
  rw [inner_smul_right]
  rw [show Complex.re ((coeffPlus C l m : ℂ) * ⟪v, v⟫) = coeffPlus C l m * Complex.re ⟪v, v⟫ by
    simp [Complex.mul_re]]
  have hv : Complex.re ⟪v, v⟫ = ‖v‖^2 := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) v)
  rw [hv]

lemma inner_Lminus_eq (A : AngularMomentum (H := H) C) (x y : H) :
    ⟪A.Lminus x, y⟫ = ⟪x, A.Lplus y⟫ := by
  simp only [Lplus, Lminus, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]
  rw [A.symmetric_x x y, A.symmetric_y x y]
  simp [Complex.conj_I]

lemma inner_Lminus_self (A : AngularMomentum (H := H) C) (v : H) :
    ⟪A.Lminus v, A.Lminus v⟫ = ⟪v, (A.Lplus * A.Lminus) v⟫ := by
  rw [inner_Lminus_eq]
  rfl

lemma norm_sq_Lminus (A : AngularMomentum (H := H) C) (v : H) :
    ‖A.Lminus v‖^2 = Complex.re ⟪v, (A.Lplus * A.Lminus) v⟫ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) (A.Lminus v)]
  rw [inner_Lminus_self]
  rfl

lemma norm_sq_Lminus_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    ‖A.Lminus v‖^2 = coeffMinus C l m * ‖v‖^2 := by
  rw [norm_sq_Lminus]
  rw [Lplus_Lminus_of_joint A hL2 hLz]
  rw [coeffMinus_complex]
  rw [inner_smul_right]
  rw [show Complex.re ((coeffMinus C l m : ℂ) * ⟪v, v⟫) = coeffMinus C l m * Complex.re ⟪v, v⟫ by
    simp [Complex.mul_re]]
  have hv : Complex.re ⟪v, v⟫ = ‖v‖^2 := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) v)
  rw [hv]

lemma coeffPlus_factor (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) :
    ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))
      = ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) := by ring

lemma coeffMinus_factor (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) :
    ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))
      = ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) := by ring

lemma upper_of_coeffPlus_nonneg {l : ℕ} {m : ℤ}
    (h : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))) :
    (m : ℝ) ≤ (l : ℝ) := by
  rw [show ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))
      = ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) by ring] at h
  by_contra hlt
  push_neg at hlt
  have h1 : (l : ℝ) - (m : ℝ) < 0 := by linarith
  have h2 : 0 < (l : ℝ) + (m : ℝ) + 1 := by
    have hl : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.zero_le l
    linarith
  have hneg : ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  linarith

lemma lower_of_coeffPlus_nonneg {l : ℕ} {m : ℤ}
    (h : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))) :
    -(l : ℝ) - 1 ≤ (m : ℝ) := by
  rw [show ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))
      = ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) by ring] at h
  by_contra hlt
  push_neg at hlt
  have h1 : 0 < (l : ℝ) - (m : ℝ) := by linarith
  have h2 : (l : ℝ) + (m : ℝ) + 1 < 0 := by linarith
  have hneg : ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) < 0 :=
    mul_neg_of_pos_of_neg h1 h2
  linarith

lemma upper_of_coeffMinus_nonneg {l : ℕ} {m : ℤ}
    (h : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))) :
    (m : ℝ) ≤ (l : ℝ) + 1 := by
  rw [show ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))
      = ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) by ring] at h
  by_contra hlt
  push_neg at hlt
  have h1 : (l : ℝ) - (m : ℝ) + 1 < 0 := by linarith
  have h2 : 0 < (l : ℝ) + (m : ℝ) := by
    have hl : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.zero_le l
    linarith
  have hneg : ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  linarith

lemma lower_of_coeffMinus_nonneg {l : ℕ} {m : ℤ}
    (h : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))) :
    -(l : ℝ) ≤ (m : ℝ) := by
  rw [show ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))
      = ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) by ring] at h
  by_contra hlt
  push_neg at hlt
  have h1 : 0 < (l : ℝ) - (m : ℝ) + 1 := by linarith
  have h2 : (l : ℝ) + (m : ℝ) < 0 := by linarith
  have hneg : ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg h1 h2
  linarith

lemma bounds_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hv : v ≠ 0)
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    -(l : ℤ) ≤ m ∧ m ≤ (l : ℤ) := by
  have hplus := norm_sq_Lplus_of_joint A hL2 hLz
  have hminus := norm_sq_Lminus_of_joint A hL2 hLz
  have hvpos : 0 < ‖v‖^2 := by
    rw [pow_two]
    exact mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
  have hcplus : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) := by
    have hnn : 0 ≤ coeffPlus C l m := by
      have := sq_nonneg ‖A.Lplus v‖
      nlinarith [hplus, hvpos]
    have hh2 : 0 < (hbar C)^2 := sq_pos_of_pos (hbar_pos C)
    have hcomm : 0 ≤ (hbar C)^2 * ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) := by
      rw [mul_comm]
      simpa [coeffPlus] using hnn
    exact nonneg_of_mul_nonneg_right hcomm hh2
  have hcminus : 0 ≤ ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) := by
    have hnn : 0 ≤ coeffMinus C l m := by
      have := sq_nonneg ‖A.Lminus v‖
      nlinarith [hminus, hvpos]
    have hh2 : 0 < (hbar C)^2 := sq_pos_of_pos (hbar_pos C)
    have hcomm : 0 ≤ (hbar C)^2 * ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) := by
      rw [mul_comm]
      simpa [coeffMinus] using hnn
    exact nonneg_of_mul_nonneg_right hcomm hh2
  have hub : (m : ℝ) ≤ (l : ℝ) := upper_of_coeffPlus_nonneg hcplus
  have hlb : -(l : ℝ) ≤ (m : ℝ) := lower_of_coeffMinus_nonneg hcminus
  constructor
  · exact_mod_cast hlb
  · exact_mod_cast hub

lemma Lplus_eq_zero_iff_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hv : v ≠ 0)
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    A.Lplus v = 0 ↔ m = (l : ℤ) := by
  constructor
  · intro hzero
    have hnorm := norm_sq_Lplus_of_joint A hL2 hLz
    rw [hzero, norm_zero] at hnorm
    have hvpos : 0 < ‖v‖^2 := by
      rw [pow_two]
      exact mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
    have hc : coeffPlus C l m = 0 := by
      by_contra hc
      have hpos : 0 < coeffPlus C l m := lt_of_le_of_ne (by
        have := sq_nonneg ‖A.Lplus v‖
        nlinarith [hnorm, hvpos]) (Ne.symm hc)
      nlinarith [hnorm, hvpos]
    have hfac : ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) = 0 := by
      have h1 : ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) = 0 := by
        have h2 : ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) * (hbar C)^2 = 0 := by
          simpa [coeffPlus] using hc
        exact (mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos (hbar_pos C)).ne'
      rw [coeffPlus_factor C l m] at h1
      exact h1
    have hbounds := bounds_of_joint A hv hL2 hLz
    have hml : (m : ℝ) = (l : ℝ) := by
      rcases mul_eq_zero.mp hfac with hleft | hright
      · linarith
      · have hge : -(l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbounds.1
        linarith
    exact_mod_cast hml
  · intro hm
    subst hm
    have hnorm := norm_sq_Lplus_of_joint A hL2 hLz
    have hc : coeffPlus C l (l : ℤ) = 0 := by
      unfold coeffPlus
      have hzero : ((l : ℝ) * ((l : ℝ) + 1) - (((l : ℤ) : ℝ)) * ((((l : ℤ) : ℝ)) + 1)) = 0 := by
        push_cast
        ring
      rw [hzero, zero_mul]
    rw [hc, zero_mul] at hnorm
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)

lemma Lminus_eq_zero_iff_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hv : v ≠ 0)
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    A.Lminus v = 0 ↔ m = -(l : ℤ) := by
  constructor
  · intro hzero
    have hnorm := norm_sq_Lminus_of_joint A hL2 hLz
    rw [hzero, norm_zero] at hnorm
    have hvpos : 0 < ‖v‖^2 := by
      rw [pow_two]
      exact mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
    have hc : coeffMinus C l m = 0 := by
      by_contra hc
      have hpos : 0 < coeffMinus C l m := lt_of_le_of_ne (by
        have := sq_nonneg ‖A.Lminus v‖
        nlinarith [hnorm, hvpos]) (Ne.symm hc)
      nlinarith [hnorm, hvpos]
    have hfac : ((l : ℝ) - (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ)) = 0 := by
      have h1 : ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) = 0 := by
        have h2 : ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) * (hbar C)^2 = 0 := by
          simpa [coeffMinus] using hc
        exact (mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos (hbar_pos C)).ne'
      rw [coeffMinus_factor C l m] at h1
      exact h1
    have hbounds := bounds_of_joint A hv hL2 hLz
    have hml : (m : ℝ) = -(l : ℝ) := by
      rcases mul_eq_zero.mp hfac with hleft | hright
      · have hle : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hbounds.2
        linarith
      · linarith
    exact_mod_cast hml
  · intro hm
    subst hm
    have hnorm := norm_sq_Lminus_of_joint A hL2 hLz
    have hc : coeffMinus C l (-(l : ℤ)) = 0 := by
      unfold coeffMinus
      have hzero : ((l : ℝ) * ((l : ℝ) + 1) - ((-(l : ℤ) : ℤ) : ℝ) * ((((-(l : ℤ) : ℤ) : ℝ)) - 1)) = 0 := by
        push_cast
        ring
      rw [hzero, zero_mul]
    rw [hc, zero_mul] at hnorm
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)

lemma Lz_Lplus_of_joint (A : AngularMomentum (H := H) C) {m : ℤ} {v : H}
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    A.Lz (A.Lplus v) = (((m + 1 : ℤ) : ℂ) * (hbar C : ℂ)) • A.Lplus v := by
  rw [Lz_Lplus_apply, hLz, map_smul]
  rw [← add_smul]
  congr 1
  push_cast
  ring

lemma Lminus_Lplus_eq_coeffPlus (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    A.Lminus (A.Lplus v) = ((coeffPlus C l m : ℂ)) • v := by
  rw [← Module.End.mul_apply, Lminus_Lplus_of_joint A hL2 hLz, coeffPlus_complex]

lemma L2_Lplus_of_joint (A : AngularMomentum (H := H) C) {l : ℕ} {m : ℤ} {v : H}
    (hL2 : A.L2 v = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • v)
    (hLz : A.Lz v = ((m : ℂ) * (hbar C : ℂ)) • v) :
    A.L2 (A.Lplus v) = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • A.Lplus v := by
  have hstep := Lminus_Lplus_eq_coeffPlus A hL2 hLz
  have hw := Lz_Lplus_of_joint A hLz
  have h := L2_apply_eq_Lplus_Lminus A (A.Lplus v)
  rw [Module.End.mul_apply] at h
  rw [hstep] at h
  rw [hw] at h
  simp only [map_smul, smul_smul] at h
  rw [h]
  rw [hw]
  simp only [map_smul, smul_smul]
  unfold coeffPlus
  push_cast
  module

lemma coeffPlus_weight_pos (C : ChemLean.Kernel.PhysicalConstants) {l n : ℕ} (hn : n < 2 * l) :
    0 < coeffPlus C l (weight l n) := by
  have hlt : (n : ℝ) < 2 * (l : ℝ) := by exact_mod_cast hn
  have hfac : ((l : ℝ) * ((l : ℝ) + 1) - ((weight l n : ℤ) : ℝ) * (((weight l n : ℤ) : ℝ) + 1))
      = (2 * (l : ℝ) - (n : ℝ)) * ((n : ℝ) + 1) := by
    unfold weight
    push_cast
    ring
  unfold coeffPlus
  rw [hfac]
  have hh2 : 0 < (hbar C)^2 := sq_pos_of_pos (hbar_pos C)
  have hp : 0 < (2 * (l : ℝ) - (n : ℝ)) * ((n : ℝ) + 1) := by
    apply mul_pos
    · linarith
    · positivity
  exact mul_pos hp hh2

lemma coeffPlus_weight_top (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) :
    coeffPlus C l (weight l (2 * l)) = 0 := by
  unfold coeffPlus weight
  have hfac : ((l : ℝ) * ((l : ℝ) + 1) - ((((2 * l : ℕ) : ℤ) - (l : ℤ) : ℤ) : ℝ)
      * ((((((2 * l : ℕ) : ℤ) - (l : ℤ) : ℤ) : ℝ)) + 1)) = 0 := by
    push_cast
    ring
  rw [hfac, zero_mul]

lemma ladderVec_succ (A : AngularMomentum (H := H) C) (v : H) (n : ℕ) :
    ladderVec A v (n + 1) = A.Lplus (ladderVec A v n) := by
  simp [ladderVec, pow_succ']

lemma weight_zero (l : ℕ) : weight l 0 = -(l : ℤ) := by
  simp [weight]

lemma weight_succ (l n : ℕ) : weight l (n + 1) = weight l n + 1 := by
  simp [weight]
  ring

lemma ladder_state (A : AngularMomentum (H := H) C) {l : ℕ} (W : LowestWeight A l) :
    ∀ n ≤ 2 * l, IsLadderState A l n (ladderVec A W.vec n) := by
  intro n
  induction n with
  | zero =>
      intro _
      have h0 : ladderVec A W.vec 0 = W.vec := by simp [ladderVec]
      refine ⟨W.ne_zero, W.L2_eigen, ?_⟩
      · rw [h0, weight_zero]
        simpa using W.Lz_eigen
  | succ n ih =>
      intro hn
      have hn' : n ≤ 2 * l := Nat.le_of_succ_le hn
      have hstate := ih hn'
      obtain ⟨hne, hL2, hLz⟩ := hstate
      have hnlt : n < 2 * l := Nat.lt_of_succ_le hn
      have hcoeff : 0 < coeffPlus C l (weight l n) := coeffPlus_weight_pos C hnlt
      have hnorm := norm_sq_Lplus_of_joint A hL2 hLz
      have hvne : ladderVec A W.vec (n + 1) ≠ 0 := by
        rw [ladderVec_succ]
        intro hzero
        rw [hzero, norm_zero] at hnorm
        have hvpos : 0 < ‖ladderVec A W.vec n‖^2 := by
          rw [pow_two]
          exact mul_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne)
        nlinarith
      refine ⟨hvne, ?_, ?_⟩
      · rw [ladderVec_succ]
        exact L2_Lplus_of_joint A hL2 hLz
      · rw [ladderVec_succ]
        rw [Lz_Lplus_of_joint A hLz]
        congr 1
        rw [weight_succ]

lemma ladderVec_top_zero (A : AngularMomentum (H := H) C) {l : ℕ} (W : LowestWeight A l) :
    ladderVec A W.vec (2 * l + 1) = 0 := by
  have hstate := ladder_state A W (2 * l) (Nat.le_refl _)
  obtain ⟨hne, hL2, hLz⟩ := hstate
  have hnorm := norm_sq_Lplus_of_joint A hL2 hLz
  have htop : coeffPlus C l (weight l (2 * l)) = 0 := coeffPlus_weight_top C l
  rw [htop, zero_mul] at hnorm
  rw [ladderVec_succ]
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm)

lemma weight_eigenvalue_injective (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) :
    Function.Injective (fun i : Fin (2 * l + 1) =>
      (((weight l (i : ℕ) : ℤ) : ℂ) * (hbar C : ℂ))) := by
  intro i j hij
  have hh : (hbar C : ℂ) ≠ 0 := by
    exact_mod_cast (hbar_pos C).ne'
  have h1 : ((weight l (i : ℕ) : ℤ) : ℂ) = ((weight l (j : ℕ) : ℤ) : ℂ) :=
    mul_right_cancel₀ hh hij
  have h2 : weight l (i : ℕ) = weight l (j : ℕ) := by exact_mod_cast h1
  have h3 : (i : ℤ) = (j : ℤ) := by
    have hi : (i : ℤ) - (l : ℤ) = (j : ℤ) - (l : ℤ) := by simpa [weight] using h2
    omega
  exact Fin.ext (by exact_mod_cast h3)

theorem multiplet_linearIndependent (A : AngularMomentum (H := H) C) {l : ℕ} (W : LowestWeight A l) :
    LinearIndependent ℂ (fun i : Fin (2 * l + 1) => ladderVec A W.vec (i : ℕ)) := by
  let μ : Fin (2 * l + 1) → ℂ := fun i =>
    (((weight l (i : ℕ) : ℤ) : ℂ) * (hbar C : ℂ))
  have hμ : Function.Injective μ := weight_eigenvalue_injective C l
  have h_eigen : ∀ i : Fin (2 * l + 1), Module.End.HasEigenvector A.Lz (μ i) (ladderVec A W.vec (i : ℕ)) := by
    intro i
    have hi : (i : ℕ) ≤ 2 * l := Nat.le_of_lt_succ i.isLt
    have hstate := ladder_state A W (i : ℕ) hi
    obtain ⟨hne, _hL2, hLz⟩ := hstate
    exact Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr hLz, hne⟩
  exact Module.End.eigenvectors_linearIndependent' A.Lz μ hμ
    (fun i : Fin (2 * l + 1) => ladderVec A W.vec (i : ℕ)) h_eigen

theorem multiplet_dimension (A : AngularMomentum (H := H) C) {l : ℕ} (W : LowestWeight A l) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin (2 * l + 1) => ladderVec A W.vec (i : ℕ))))
      = 2 * l + 1 := by
  rw [finrank_span_eq_card (multiplet_linearIndependent A W), Fintype.card_fin]

theorem orbital_angular_momentum_quantization (A : AngularMomentum (H := H) C)
    {l : ℕ} {m : ℤ} (E : JointEigenvector A l m) :
    (-(l : ℤ) ≤ m ∧ m ≤ (l : ℤ)) ∧
    (A.Lplus E.vec = 0 ↔ m = (l : ℤ)) ∧
    (A.Lminus E.vec = 0 ↔ m = -(l : ℤ)) := by
  refine ⟨bounds_of_joint A E.ne_zero E.L2_eigen E.Lz_eigen, ?_, ?_⟩
  · exact Lplus_eq_zero_iff_of_joint A E.ne_zero E.L2_eigen E.Lz_eigen
  · exact Lminus_eq_zero_iff_of_joint A E.ne_zero E.L2_eigen E.Lz_eigen

theorem multiplet_structure (A : AngularMomentum (H := H) C) {l : ℕ}
    (W : LowestWeight A l) :
    LinearIndependent ℂ (fun i : Fin (2 * l + 1) => ladderVec A W.vec (i : ℕ)) ∧
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun i : Fin (2 * l + 1) => ladderVec A W.vec (i : ℕ))))
      = 2 * l + 1 ∧
    ladderVec A W.vec (2 * l + 1) = 0 := by
  exact ⟨multiplet_linearIndependent A W, multiplet_dimension A W, ladderVec_top_zero A W⟩

end AngularMomentum
end
end LEIG
