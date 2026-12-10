/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172),
  one-dimensional and extremal-eigenvalue lemmas.

  * `lam_last_nonneg`, `lam_first_nonpos` — the extremal eigenvalues of a pointwise
    positive/negative semidefinite perturbation;
  * `lam_one` — in dimension one the unique eigenvalue is the real diagonal entry;
  * `ChemLean.WeylHerm.OneDim` — concrete one-dimensional matrices used by the
    non-triviality checks (`isPosSemidef_mat`, `not_isPosSemidef_mat`,
    `energy_mat`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.SpectralBounds

open Matrix
open scoped ComplexConjugate
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

namespace ChemLean.WeylHerm

/-- For a positive semidefinite Hermitian matrix, the smallest (zero-based last) eigenvalue is
nonnegative. -/
lemma lam_last_nonneg {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (hBpsd : IsPosSemidef B) (hN : 1 ≤ N) :
    0 ≤ lam hB (N - 1) (by omega) := by
  classical
  let b := (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin
  have hb := (toSymm hB).apply_eigenvectorBasis finrank_euclideanSpace_fin ⟨N - 1, by omega⟩
  have hpos := hBpsd (b ⟨N - 1, by omega⟩)
  have hinner : (⟪b ⟨N - 1, by omega⟩, B.toEuclideanLin (b ⟨N - 1, by omega⟩)⟫_ℂ).re =
      lam hB (N - 1) (by omega) := by
    rw [hb, inner_smul_right]
    have h1 : ⟪b ⟨N - 1, by omega⟩, b ⟨N - 1, by omega⟩⟫_ℂ = 1 :=
      b.inner_eq_one _
    rw [h1]
    simp [lam, b]
  rwa [hinner] at hpos

/-- For a negative semidefinite Hermitian matrix, the largest (zero-based first) eigenvalue is
nonpositive. -/
lemma lam_first_nonpos {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (hBnsd : IsNegSemidef B) (hN : 1 ≤ N) :
    lam hB 0 (by omega) ≤ 0 := by
  classical
  let b := (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin
  have hb := (toSymm hB).apply_eigenvectorBasis finrank_euclideanSpace_fin ⟨0, by omega⟩
  have hpos := hBnsd (b ⟨0, by omega⟩)
  have hinner : (⟪b ⟨0, by omega⟩, B.toEuclideanLin (b ⟨0, by omega⟩)⟫_ℂ).re =
      lam hB 0 (by omega) := by
    rw [hb, inner_smul_right]
    have h1 : ⟪b ⟨0, by omega⟩, b ⟨0, by omega⟩⟫_ℂ = 1 :=
      b.inner_eq_one _
    rw [h1]
    simp [lam, b]
  rw [hinner] at hpos
  exact hpos

/-- In one dimension the unique (zero-based) eigenvalue is the real diagonal entry. -/
lemma lam_one {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.IsHermitian) :
    lam hA 0 (by omega) = (A 0 0).re := by
  classical
  let b := (toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin
  have hb := (toSymm hA).apply_eigenvectorBasis finrank_euclideanSpace_fin (⟨0, by omega⟩ :
    Fin 1)
  have hAvec : A.toEuclideanLin (b ⟨0, by omega⟩) = (A 0 0) • b ⟨0, by omega⟩ := by
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  have hR : (⟪b ⟨0, by omega⟩, A.toEuclideanLin (b ⟨0, by omega⟩)⟫_ℂ).re = (A 0 0).re := by
    rw [hAvec, inner_smul_right]
    have h1 : ⟪b ⟨0, by omega⟩, b ⟨0, by omega⟩⟫_ℂ = 1 := b.inner_eq_one _
    rw [h1]
    simp
  rw [← hR]
  have hexp := inner_re_eq_sum (toSymm hA) finrank_euclideanSpace_fin (b ⟨0, by omega⟩)
  rw [hexp]
  have hrepr : ((toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin).repr
      (b ⟨0, by omega⟩) = EuclideanSpace.single (0 : Fin 1) (1 : ℂ) :=
    b.repr_self (⟨0, by omega⟩ : Fin 1)
  rw [hrepr]
  simp only [PiLp.ofLp_single, Pi.single_apply, Fin.sum_univ_one, norm_one, one_pow,
    mul_one]
  simp [lam, b]

namespace OneDim

/-- The one-dimensional Hermitian matrix with real entry `r`. -/
def mat (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (r : ℂ)

lemma mat_hermitian (r : ℝ) : (mat r).IsHermitian := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mat]

lemma energy_congr {N : ℕ} {A A' : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (h : A = A') (p : ℕ) : energy hA p = energy hA' p := by
  subst h
  rfl

lemma energy_mat (r : ℝ) : energy (mat_hermitian r) 1 = r := by
  rw [energy_eq (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 1)]
  have h := lam_one (A := mat r) (hA := mat_hermitian r)
  simpa [mat] using h

lemma toEuclideanLin_mat (r : ℝ) (ψ : EuclideanSpace ℂ (Fin 1)) :
    (mat r).toEuclideanLin ψ = (r : ℂ) • ψ := by
  ext i
  fin_cases i
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma isPosSemidef_mat {r : ℝ} (hr : 0 ≤ r) : IsPosSemidef (mat r) := by
  intro ψ
  rw [toEuclideanLin_mat, inner_smul_right]
  have h1 : ⟪ψ, ψ⟫_ℂ = (↑(‖ψ‖ ^ 2) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_num
  rw [h1]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [mul_nonneg hr (sq_nonneg (‖ψ‖))]

lemma not_isPosSemidef_mat {r : ℝ} (hr : r < 0) : ¬ IsPosSemidef (mat r) := by
  intro h
  have hpos := h (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
  have hval : (⟪EuclideanSpace.single (0 : Fin 1) (1 : ℂ),
      (mat r).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))⟫_ℂ).re = r := by
    rw [toEuclideanLin_mat, inner_smul_right]
    have h1 : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℂ),
        EuclideanSpace.single (0 : Fin 1) (1 : ℂ)⟫_ℂ = 1 := by
      simp
    rw [h1]
    simp
  rw [hval] at hpos
  linarith

end OneDim

end ChemLean.WeylHerm
