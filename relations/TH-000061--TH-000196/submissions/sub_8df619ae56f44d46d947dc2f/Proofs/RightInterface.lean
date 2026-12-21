/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000196
  version: 1
  submission_id: sub_2770ad891f6a1dd5b34087c8
  repo_commit: d3f0ee5ba1d7120faed29079828680cba109c91b

  Source: accepted formalization of "Spin-One-Half Algebra and Pauli Matrix Representation".
  Import lines of local modules removed and source files concatenated in
  dependency order, so the union compiles as one module.  Declaration names
  and signatures are unchanged.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- ===== Definitions.lean ===== -/
/-
  Definitions for TH-000196: Spin-One-Half Algebra and Pauli Matrix
  Representation.

  The spin-one-half intrinsic representation lives on `C^2`.  Matrices are
  `2 × 2` complex matrices, Pauli matrices are defined on the three coordinate
  axes, and spin operators are obtained by the card's scaling
  `S_i = hbar * sigma_i / 2`.  The reduced Planck constant is built from the
  kernel's positive Planck constant `PhysicalConstants.h` via `hbar = h / (2 pi)`
  (the kernel gap `reduced_planck_constant` is recorded in `report.json`).
-/


open Matrix Complex

namespace SPINHALF

noncomputable section

/-- `2 × 2` complex matrices acting on the two-dimensional spin space `C^2`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The three coordinate axes `x, y, z` used to index Pauli and spin matrices. -/
inductive Axis | x | y | z deriving DecidableEq, Repr

instance : Fintype Axis where
  elems := {Axis.x, Axis.y, Axis.z}
  complete := by intro a; cases a <;> simp

/-- Commutator `[A,B] = AB - BA`. -/
def commutator (A B : Mat2) : Mat2 := A * B - B * A

/-- Anticommutator `{A,B} = AB + BA`. -/
def anticommutator (A B : Mat2) : Mat2 := A * B + B * A

/-- The `2 × 2` identity matrix `I`. -/
def identity : Mat2 := 1

/-- The first Pauli matrix `sigma_x`. -/
def sigmaX : Mat2 := !![0, 1; 1, 0]

/-- The second Pauli matrix `sigma_y`. -/
def sigmaY : Mat2 := !![0, -I; I, 0]

/-- The third Pauli matrix `sigma_z`. -/
def sigmaZ : Mat2 := !![1, 0; 0, -1]

/-- Pauli matrices indexed by the axis `Axis`. -/
def pauli : Axis → Mat2
  | .x => sigmaX
  | .y => sigmaY
  | .z => sigmaZ

/-- The Levi-Civita symbol on the three coordinate axes, with values `1`, `-1`, `0`. -/
def leviCivita : Axis → Axis → Axis → ℤ
  | .x, .y, .z => 1
  | .y, .z, .x => 1
  | .z, .x, .y => 1
  | .x, .z, .y => -1
  | .z, .y, .x => -1
  | .y, .x, .z => -1
  | _, _, _ => 0

/-- The Kronecker delta `delta_{ij}` as a complex scalar `1` or `0`. -/
def kroneckerDelta (i j : Axis) : ℂ := if i = j then 1 else 0

/-- The reduced Planck constant `hbar = h / (2 pi)` derived from the kernel
    `PhysicalConstants.h`. -/
def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

/-- Spin operators for an arbitrary reduced Planck constant value `hb`:
    `S_i(hb) = (hb / 2) * sigma_i`. -/
def spinOf (hb : ℝ) (i : Axis) : Mat2 :=
  (((hb : ℂ) / 2) • pauli i)

/-- Spin-one-half operators `S_i = hbar * sigma_i / 2` using the kernel
    `PhysicalConstants`. -/
def spin (C : ChemLean.Kernel.PhysicalConstants) (i : Axis) : Mat2 :=
  spinOf (hbar C) i

/-- Total angular-momentum square `S^2 = S_x^2 + S_y^2 + S_z^2`. -/
def spinSquared (hb : ℝ) : Mat2 :=
  spinOf hb .x * spinOf hb .x + spinOf hb .y * spinOf hb .y +
    spinOf hb .z * spinOf hb .z

/-- A real unit vector `n = (x, y, z)` with `x^2 + y^2 + z^2 = 1`. -/
structure RealUnitVector where
  x : ℝ
  y : ℝ
  z : ℝ
  norm_sq : x ^ 2 + y ^ 2 + z ^ 2 = 1

/-- `n · sigma = n_x sigma_x + n_y sigma_y + n_z sigma_z`. -/
def nDotSigma (u : RealUnitVector) : Mat2 :=
  ((u.x : ℂ) • sigmaX + (u.y : ℂ) • sigmaY + (u.z : ℂ) • sigmaZ)

/-- `n · S` for an arbitrary reduced Planck constant value `hb`. -/
def nDotSpinOf (hb : ℝ) (u : RealUnitVector) : Mat2 :=
  (((hb : ℂ) / 2) • nDotSigma u)

/-- `n · S` for the physical reduced Planck constant from `PhysicalConstants`. -/
def nDotSpin (C : ChemLean.Kernel.PhysicalConstants) (u : RealUnitVector) : Mat2 :=
  nDotSpinOf (hbar C) u

/-- A nonzero column vector `v` is an eigenvector of `A` with eigenvalue `mu`
    if `A *ᵥ v = mu • v`. -/
def MatrixEigenvector (A : Mat2) (μ : ℂ) (v : Fin 2 → ℂ) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = μ • v

/-- `mu` is a matrix eigenvalue of `A` if an eigenvector exists. -/
def MatrixEigenvalue (A : Mat2) (μ : ℂ) : Prop :=
  ∃ v, MatrixEigenvector A μ v

/-- The spin-up basis vector `(1, 0)^T`. -/
def spinUp : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- The spin-down basis vector `(0, 1)^T`. -/
def spinDown : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1

/-- The eigenspace of a `2 × 2` complex matrix `A` for a scalar `mu`, as a
    complex submodule of `C^2`. -/
def matrixEigenspace (A : Mat2) (μ : ℂ) : Submodule ℂ (Fin 2 → ℂ) :=
  Module.End.eigenspace (Matrix.mulVecLin A) μ

end

end SPINHALF

/- ===== Statements.lean ===== -/
/-
  Statements and proofs for TH-000196: Spin-One-Half Algebra and Pauli
  Matrix Representation.

  The file proves the Pauli commutator and anticommutator relations, the
  spin-one-half angular-momentum commutation relations and Casimir value,
  the unit-vector projection identities and spectrum, and the decomposition
  of `C^2` into the two one-dimensional `S_z` eigenspaces (spin up/down).
  It also proves the Pauli basis expansion expressing the completeness of the
  two-dimensional matrix algebra described on the card.
-/


open Matrix Complex

namespace SPINHALF

noncomputable section

theorem sum_axis_mat (f : Axis → Mat2) :
    (∑ k : Axis, f k) = f .x + f .y + f .z := by
  rw [show (Finset.univ : Finset Axis) = {Axis.x, Axis.y, Axis.z} by
    ext a; cases a <;> simp [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]]
  simp [Finset.sum_insert, Finset.sum_singleton]
  rw [add_assoc]

theorem sigma_commutator (i j : Axis) :
    commutator (pauli i) (pauli j) =
      ∑ k : Axis, ((2 * I * (leviCivita i j k : ℂ)) • pauli k) := by
  fin_cases i <;> fin_cases j <;>
    rw [sum_axis_mat] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [commutator, pauli, sigmaX, sigmaY, sigmaZ, leviCivita,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem sigma_anticommutator (i j : Axis) :
    anticommutator (pauli i) (pauli j) =
      ((2 * kroneckerDelta i j) • identity) := by
  fin_cases i <;> fin_cases j <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [anticommutator, pauli, sigmaX, sigmaY, sigmaZ, identity, kroneckerDelta,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;>
    norm_num

theorem hbar_pos (C : ChemLean.Kernel.PhysicalConstants) : 0 < hbar C := by
  unfold hbar
  exact div_pos C.h_pos (mul_pos (by norm_num) Real.pi_pos)

theorem hbar_ne_zero (C : ChemLean.Kernel.PhysicalConstants) : (hbar C : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (hbar_pos C))

theorem spinOf_commutator (hb : ℝ) (i j : Axis) :
    commutator (spinOf hb i) (spinOf hb j) =
      ∑ k : Axis, ((I * (hb : ℂ) * (leviCivita i j k : ℂ)) • spinOf hb k) := by
  fin_cases i <;> fin_cases j <;>
    rw [sum_axis_mat] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [commutator, spinOf, pauli, sigmaX, sigmaY, sigmaZ, leviCivita,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem spinOf_casimir (hb : ℝ) :
    spinSquared hb = ((3 * (hb : ℂ) ^ 2 / 4) • identity) := by
  ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [spinSquared, spinOf, pauli, sigmaX, sigmaY, sigmaZ, identity,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem nDotSigma_trace (u : RealUnitVector) :
    Matrix.trace (nDotSigma u) = 0 := by
  simp [Matrix.trace, nDotSigma, sigmaX, sigmaY, sigmaZ, Fin.sum_univ_two]

theorem nDotSigma_sq (u : RealUnitVector) :
    nDotSigma u * nDotSigma u = identity := by
  have hcast : (u.x : ℂ) ^ 2 + (u.y : ℂ) ^ 2 + (u.z : ℂ) ^ 2 = 1 := by
    exact_mod_cast u.norm_sq
  ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [nDotSigma, sigmaX, sigmaY, sigmaZ, identity, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;>
    try rw [← hcast] <;> ring

theorem trace_identity : Matrix.trace identity = 2 := by
  simp [identity, Matrix.trace, Fin.sum_univ_two]

theorem trace_neg_identity : Matrix.trace (-identity) = -2 := by
  simp [identity, Matrix.trace, Fin.sum_univ_two]

theorem eigenvector_neg_one_of_sq_one_of_ne_identity (A : Mat2)
    (hsq : A * A = identity) (hne : A ≠ identity) :
    MatrixEigenvalue A (-1) := by
  have hsub_ne : A - identity ≠ 0 := sub_ne_zero.mpr hne
  have hlin_ne : Matrix.mulVecLin (A - identity) ≠ 0 := by
    intro hlin
    apply hsub_ne
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply']
    simpa using hlin
  have h_exists : ∃ v : Fin 2 → ℂ, Matrix.mulVecLin (A - identity) v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hlin_ne
    apply LinearMap.ext
    intro v
    simpa using h v
  rcases h_exists with ⟨v, hv⟩
  let w : Fin 2 → ℂ := Matrix.mulVecLin (A - identity) v
  have hw_ne : w ≠ 0 := hv
  have hsq1 : A * A = 1 := by simpa [identity] using hsq
  have hprod : (A + identity) * (A - identity) = 0 := by
    simp only [identity]
    noncomm_ring [hsq1]
  have hzw : (A + identity) *ᵥ w = 0 := by
    have h := congrArg (fun M : Mat2 => M *ᵥ v) hprod
    simpa [w, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h
  have hsum : A *ᵥ w + w = 0 := by
    simpa [identity, Matrix.add_mulVec] using hzw
  have hneg : A *ᵥ w = -w := by
    rw [eq_neg_iff_add_eq_zero]
    exact hsum
  refine ⟨w, hw_ne, ?_⟩
  simpa using hneg

theorem eigenvector_one_of_sq_one_of_ne_neg_identity (A : Mat2)
    (hsq : A * A = identity) (hne : A ≠ -identity) :
    MatrixEigenvalue A 1 := by
  have hsub_ne : A + identity ≠ 0 := by
    intro h
    apply hne
    have : A = -identity := by
      calc A = A + identity - identity := by abel
        _ = 0 - identity := by rw [h]
        _ = -identity := by simp
    exact this
  have hlin_ne : Matrix.mulVecLin (A + identity) ≠ 0 := by
    intro hlin
    apply hsub_ne
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply']
    simpa using hlin
  have h_exists : ∃ v : Fin 2 → ℂ, Matrix.mulVecLin (A + identity) v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hlin_ne
    apply LinearMap.ext
    intro v
    simpa using h v
  rcases h_exists with ⟨v, hv⟩
  let w : Fin 2 → ℂ := Matrix.mulVecLin (A + identity) v
  have hw_ne : w ≠ 0 := hv
  have hsq1 : A * A = 1 := by simpa [identity] using hsq
  have hprod : (A - identity) * (A + identity) = 0 := by
    simp only [identity]
    noncomm_ring [hsq1]
  have hzw : (A - identity) *ᵥ w = 0 := by
    have h := congrArg (fun M : Mat2 => M *ᵥ v) hprod
    simpa [w, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h
  have hsub : A *ᵥ w - w = 0 := by
    simpa [identity, Matrix.sub_mulVec] using hzw
  have hpos : A *ᵥ w = w := sub_eq_zero.mp hsub
  refine ⟨w, hw_ne, ?_⟩
  simpa using hpos

theorem eigenvalues_of_sq_one_trace_zero (A : Mat2)
    (hsq : A * A = identity) (htr : Matrix.trace A = 0) :
    MatrixEigenvalue A 1 ∧ MatrixEigenvalue A (-1) ∧
      ∀ μ, MatrixEigenvalue A μ → μ = 1 ∨ μ = -1 := by
  have hne_one : A ≠ identity := by
    intro h
    have htr' : Matrix.trace A = 2 := by
      rw [h]
      exact trace_identity
    rw [htr] at htr'
    norm_num at htr'
  have hne_neg_one : A ≠ -identity := by
    intro h
    have htr' : Matrix.trace A = -2 := by
      rw [h]
      exact trace_neg_identity
    rw [htr] at htr'
    norm_num at htr'
  refine ⟨eigenvector_one_of_sq_one_of_ne_neg_identity A hsq hne_neg_one,
    eigenvector_neg_one_of_sq_one_of_ne_identity A hsq hne_one, ?_⟩
  intro μ ⟨v, hv_ne, hv_eq⟩
  have hA2v : A *ᵥ (A *ᵥ v) = v := by
    calc
      A *ᵥ (A *ᵥ v) = (A * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = identity *ᵥ v := by rw [hsq]
      _ = v := by simp [identity]
  have hsqv : μ ^ 2 • v = v := by
    calc
      μ ^ 2 • v = μ • (μ • v) := by simp [sq, smul_smul]
      _ = μ • (A *ᵥ v) := by rw [hv_eq]
      _ = A *ᵥ (μ • v) := by rw [Matrix.mulVec_smul]
      _ = A *ᵥ (A *ᵥ v) := by rw [hv_eq]
      _ = v := hA2v
  have hzero : (μ ^ 2 - 1) • v = 0 := by
    rw [sub_smul, one_smul, hsqv, sub_self]
  have hμ2 : μ ^ 2 = 1 := by
    rcases (smul_eq_zero.mp hzero) with hscalar | hv0
    · exact sub_eq_zero.mp hscalar
    · exact absurd hv0 hv_ne
  have hfactor : (μ - 1) * (μ + 1) = 0 := by
    calc
      (μ - 1) * (μ + 1) = μ ^ 2 - 1 := by ring
      _ = 0 := by rw [hμ2]; ring
  rcases mul_eq_zero.mp hfactor with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact add_eq_zero_iff_eq_neg.mp h2

theorem scaled_eigenvalues (a : ℂ) (A : Mat2) (hsq : A * A = identity)
    (hspec : MatrixEigenvalue A 1 ∧ MatrixEigenvalue A (-1) ∧
      ∀ μ, MatrixEigenvalue A μ → μ = 1 ∨ μ = -1) :
    MatrixEigenvalue (a • A) a ∧ MatrixEigenvalue (a • A) (-a) ∧
      ∀ μ, MatrixEigenvalue (a • A) μ → μ = a ∨ μ = -a := by
  rcases hspec with ⟨hplus, hminus, hcomplete⟩
  have hplus' : MatrixEigenvalue (a • A) a := by
    rcases hplus with ⟨v, hvne, hv⟩
    refine ⟨v, hvne, ?_⟩
    calc
      (a • A) *ᵥ v = a • (A *ᵥ v) := by rw [Matrix.smul_mulVec]
      _ = a • ((1 : ℂ) • v) := by rw [hv]
      _ = a • v := by simp
  have hminus' : MatrixEigenvalue (a • A) (-a) := by
    rcases hminus with ⟨v, hvne, hv⟩
    refine ⟨v, hvne, ?_⟩
    calc
      (a • A) *ᵥ v = a • (A *ᵥ v) := by rw [Matrix.smul_mulVec]
      _ = a • ((-1 : ℂ) • v) := by rw [hv]
      _ = (-a) • v := by
        rw [smul_smul]
        congr 1
        ring
  have hM2 : (a • A) * (a • A) = (a ^ 2) • identity := by
    calc
      (a • A) * (a • A) = a • (A * (a • A)) := by rw [Matrix.smul_mul]
      _ = a • (a • (A * A)) := by rw [Matrix.mul_smul]
      _ = (a * a) • (A * A) := by rw [smul_smul]
      _ = (a ^ 2) • identity := by rw [hsq, sq]
  refine ⟨hplus', hminus', ?_⟩
  intro μ ⟨v, hvne, hv⟩
  have hsqv : μ ^ 2 • v = (a ^ 2) • v := by
    calc
      μ ^ 2 • v = μ • (μ • v) := by simp [sq, smul_smul]
      _ = μ • ((a • A) *ᵥ v) := by rw [hv]
      _ = (a • A) *ᵥ (μ • v) := by rw [Matrix.mulVec_smul]
      _ = (a • A) *ᵥ ((a • A) *ᵥ v) := by rw [hv]
      _ = ((a • A) * (a • A)) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (a ^ 2 • identity) *ᵥ v := by rw [hM2]
      _ = (a ^ 2) • (identity *ᵥ v) := by rw [Matrix.smul_mulVec]
      _ = (a ^ 2) • v := by simp [identity]
  have hzero : (μ ^ 2 - a ^ 2) • v = 0 := by
    rw [sub_smul, hsqv, sub_self]
  have hμ2 : μ ^ 2 = a ^ 2 := by
    rcases (smul_eq_zero.mp hzero) with hscalar | hv0
    · exact sub_eq_zero.mp hscalar
    · exact absurd hv0 hvne
  have hfactor : (μ - a) * (μ + a) = 0 := by
    calc
      (μ - a) * (μ + a) = μ ^ 2 - a ^ 2 := by ring
      _ = 0 := by rw [hμ2]; ring
  rcases mul_eq_zero.mp hfactor with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact add_eq_zero_iff_eq_neg.mp h2

theorem nDotSigma_eigenvalues (u : RealUnitVector) :
    MatrixEigenvalue (nDotSigma u) 1 ∧ MatrixEigenvalue (nDotSigma u) (-1) ∧
      ∀ μ, MatrixEigenvalue (nDotSigma u) μ → μ = 1 ∨ μ = -1 :=
  eigenvalues_of_sq_one_trace_zero (nDotSigma u) (nDotSigma_sq u) (nDotSigma_trace u)

theorem nDotSpinOf_eigenvalues (hb : ℝ) (u : RealUnitVector) :
    MatrixEigenvalue (nDotSpinOf hb u) ((hb : ℂ) / 2) ∧
    MatrixEigenvalue (nDotSpinOf hb u) (-((hb : ℂ) / 2)) ∧
      ∀ μ, MatrixEigenvalue (nDotSpinOf hb u) μ →
        μ = (hb : ℂ) / 2 ∨ μ = -((hb : ℂ) / 2) := by
  unfold nDotSpinOf
  exact scaled_eigenvalues ((hb : ℂ) / 2) (nDotSigma u) (nDotSigma_sq u)
    (nDotSigma_eigenvalues u)

theorem nDotSpin_eigenvalues (C : ChemLean.Kernel.PhysicalConstants)
    (u : RealUnitVector) :
    MatrixEigenvalue (nDotSpin C u) ((hbar C : ℂ) / 2) ∧
    MatrixEigenvalue (nDotSpin C u) (-((hbar C : ℂ) / 2)) ∧
      ∀ μ, MatrixEigenvalue (nDotSpin C u) μ →
        μ = (hbar C : ℂ) / 2 ∨ μ = -((hbar C : ℂ) / 2) := by
  simpa [nDotSpin] using nDotSpinOf_eigenvalues (hbar C) u

theorem spinUp_ne_zero : spinUp ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [spinUp] at h0

theorem spinDown_ne_zero : spinDown ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [spinDown] at h1

theorem mem_matrixEigenspace_iff (A : Mat2) (μ : ℂ) (v : Fin 2 → ℂ) :
    v ∈ matrixEigenspace A μ ↔ A *ᵥ v = μ • v := by
  simp [matrixEigenspace, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem spinZ_mulVec_up (C : ChemLean.Kernel.PhysicalConstants) :
    spin C .z *ᵥ spinUp = ((hbar C : ℂ) / 2) • spinUp := by
  ext i
  fin_cases i <;>
    simp [spin, spinOf, pauli, sigmaZ, spinUp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

theorem spinZ_mulVec_down (C : ChemLean.Kernel.PhysicalConstants) :
    spin C .z *ᵥ spinDown = (-((hbar C : ℂ) / 2)) • spinDown := by
  ext i
  fin_cases i <;>
    simp [spin, spinOf, pauli, sigmaZ, spinDown, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

theorem spinZ_eigenspace_up (C : ChemLean.Kernel.PhysicalConstants) :
    matrixEigenspace (spin C .z) ((hbar C : ℂ) / 2) =
      Submodule.span ℂ {spinUp} := by
  have ha : (hbar C : ℂ) / 2 ≠ 0 := by
    have hpos : 0 < hbar C / 2 := by linarith [hbar_pos C]
    exact_mod_cast (ne_of_gt hpos)
  ext v
  rw [mem_matrixEigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, ?_⟩
    have hcoord := congrFun hv 1
    simp [spin, spinOf, pauli, sigmaZ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hcoord
    have hzero : ((hbar C : ℂ) / 2) * v 1 = 0 := by
      have htwo : (2 : ℂ) * (((hbar C : ℂ) / 2) * v 1) = 0 := by
        linear_combination -hcoord
      have htwo_ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp htwo).resolve_left htwo_ne
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hzero).resolve_left ha
    ext i
    fin_cases i <;> simp [spinUp, hv1]
  · rintro ⟨c, rfl⟩
    calc
      spin C .z *ᵥ (c • spinUp) = c • (spin C .z *ᵥ spinUp) := by
        rw [Matrix.mulVec_smul]
      _ = c • (((hbar C : ℂ) / 2) • spinUp) := by rw [spinZ_mulVec_up]
      _ = ((hbar C : ℂ) / 2) • (c • spinUp) := by
        rw [smul_smul, smul_smul]
        congr 1
        ring

theorem spinZ_eigenspace_down (C : ChemLean.Kernel.PhysicalConstants) :
    matrixEigenspace (spin C .z) (-((hbar C : ℂ) / 2)) =
      Submodule.span ℂ {spinDown} := by
  have ha : (hbar C : ℂ) / 2 ≠ 0 := by
    have hpos : 0 < hbar C / 2 := by linarith [hbar_pos C]
    exact_mod_cast (ne_of_gt hpos)
  ext v
  rw [mem_matrixEigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 1, ?_⟩
    have hcoord := congrFun hv 0
    simp [spin, spinOf, pauli, sigmaZ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hcoord
    have hzero : ((hbar C : ℂ) / 2) * v 0 = 0 := by
      have htwo : (2 : ℂ) * (((hbar C : ℂ) / 2) * v 0) = 0 := by
        linear_combination hcoord
      have htwo_ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp htwo).resolve_left htwo_ne
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hzero).resolve_left ha
    ext i
    fin_cases i <;> simp [spinDown, hv0]
  · rintro ⟨c, rfl⟩
    calc
      spin C .z *ᵥ (c • spinDown) = c • (spin C .z *ᵥ spinDown) := by
        rw [Matrix.mulVec_smul]
      _ = c • (-((hbar C : ℂ) / 2) • spinDown) := by rw [spinZ_mulVec_down]
      _ = (-((hbar C : ℂ) / 2)) • (c • spinDown) := by
        rw [smul_smul, smul_smul]
        congr 1
        ring

theorem spinZ_eigenspace_up_finrank (C : ChemLean.Kernel.PhysicalConstants) :
    Module.finrank ℂ (matrixEigenspace (spin C .z) ((hbar C : ℂ) / 2)) = 1 := by
  rw [spinZ_eigenspace_up]
  simpa using (finrank_span_singleton (K := ℂ) (V := Fin 2 → ℂ) spinUp_ne_zero)

theorem spinZ_eigenspace_down_finrank (C : ChemLean.Kernel.PhysicalConstants) :
    Module.finrank ℂ (matrixEigenspace (spin C .z) (-((hbar C : ℂ) / 2))) = 1 := by
  rw [spinZ_eigenspace_down]
  simpa using (finrank_span_singleton (K := ℂ) (V := Fin 2 → ℂ) spinDown_ne_zero)

theorem spin_commutator (C : ChemLean.Kernel.PhysicalConstants) (i j : Axis) :
    commutator (spin C i) (spin C j) =
      ∑ k : Axis, ((I * (hbar C : ℂ) * (leviCivita i j k : ℂ)) • spin C k) := by
  simpa [spin] using spinOf_commutator (hbar C) i j

theorem spin_casimir (C : ChemLean.Kernel.PhysicalConstants) :
    spinSquared (hbar C) = ((3 * (hbar C : ℂ) ^ 2 / 4) • identity) :=
  spinOf_casimir (hbar C)

theorem matrix_eq_pauli_expansion (A : Mat2) :
    A = (((A 0 0 + A 1 1) / 2 : ℂ) • identity) +
        (((A 0 1 + A 1 0) / 2 : ℂ) • sigmaX) +
        ((I * (A 0 1 - A 1 0) / 2 : ℂ) • sigmaY) +
        (((A 0 0 - A 1 1) / 2 : ℂ) • sigmaZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [identity, sigmaX, sigmaY, sigmaZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem spin_half (C : ChemLean.Kernel.PhysicalConstants) :
    0 < hbar C ∧
    (∀ i j : Axis, commutator (pauli i) (pauli j) =
      ∑ k : Axis, ((2 * I * (leviCivita i j k : ℂ)) • pauli k)) ∧
    (∀ i j : Axis, anticommutator (pauli i) (pauli j) =
      ((2 * kroneckerDelta i j) • identity)) ∧
    (∀ i j : Axis, commutator (spin C i) (spin C j) =
      ∑ k : Axis, ((I * (hbar C : ℂ) * (leviCivita i j k : ℂ)) • spin C k)) ∧
    spinSquared (hbar C) = ((3 * (hbar C : ℂ) ^ 2 / 4) • identity) ∧
    (∀ u : RealUnitVector,
      nDotSigma u * nDotSigma u = identity ∧
      Matrix.trace (nDotSigma u) = 0 ∧
      MatrixEigenvalue (nDotSpin C u) ((hbar C : ℂ) / 2) ∧
      MatrixEigenvalue (nDotSpin C u) (-((hbar C : ℂ) / 2)) ∧
      (∀ μ : ℂ, MatrixEigenvalue (nDotSpin C u) μ →
        μ = (hbar C : ℂ) / 2 ∨ μ = -((hbar C : ℂ) / 2))) ∧
    matrixEigenspace (spin C .z) ((hbar C : ℂ) / 2) =
      Submodule.span ℂ {spinUp} ∧
    matrixEigenspace (spin C .z) (-((hbar C : ℂ) / 2)) =
      Submodule.span ℂ {spinDown} ∧
    Module.finrank ℂ (matrixEigenspace (spin C .z) ((hbar C : ℂ) / 2)) = 1 ∧
    Module.finrank ℂ (matrixEigenspace (spin C .z) (-((hbar C : ℂ) / 2))) = 1 := by
  refine ⟨hbar_pos C, sigma_commutator, sigma_anticommutator, spin_commutator C,
    spin_casimir C, ?_, spinZ_eigenspace_up C, spinZ_eigenspace_down C,
    spinZ_eigenspace_up_finrank C, spinZ_eigenspace_down_finrank C⟩
  intro u
  have hsq := nDotSigma_sq u
  have htr := nDotSigma_trace u
  have heig := nDotSpin_eigenvalues C u
  exact ⟨hsq, htr, heig.1, heig.2.1, heig.2.2⟩
end

end SPINHALF

/- ===== Proofs/Witness.lean ===== -/
/-
  Concrete non-vacuity witness for TH-000196.

  The witness sets all fields of the kernel `PhysicalConstants` to `1`
  (so `hbar = 1 / (2 pi) > 0`) and evaluates the algebra and eigenspace
  statements at the coordinate unit vectors `unitZ` and `unitX`.
-/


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
