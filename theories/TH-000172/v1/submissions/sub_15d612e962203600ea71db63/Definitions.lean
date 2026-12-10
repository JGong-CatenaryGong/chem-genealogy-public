/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172).

  Shared definitions for the formalization:

  * `ChemLean.WeylHerm.toSymm` — the symmetric `ℂ`-linear map attached to a
    Hermitian matrix;
  * `ChemLean.WeylHerm.lam` — the zero-based eigenvalue sequence in decreasing
    order (Mathlib's spectral theorem gives the eigenvalues sorted decreasing);
  * `ChemLean.WeylHerm.energy` — the card's one-based eigenvalue list
    $E_1 \le E_2 \le \dots \le E_N$ (increasing order, repeated by algebraic
    multiplicity);
  * `ChemLean.WeylHerm.opNorm` — the card's operator norm
    $\max(|E_1(H')|, |E_N(H')|)$ for a Hermitian perturbation;
  * `ChemLean.WeylHerm.IsPosSemidef` / `IsNegSemidef` — the card's pointwise
    semidefiniteness predicates $\langle\psi|H'|\psi\rangle \ge 0$ / $\le 0$;
  * `ChemLean.WeylHerm.spectralModel` — the ordered spectrum viewed as the shared
    kernel `ChemLean.Kernel.SpectralModel` (ground level first, padded above the
    top level by the largest eigenvalue), together with the Hartree energy
    convention `ChemLean.Kernel.QuantityConvention`.

  Units: all energies are carried as real numbers in Hartree atomic units
  ($E_\mathrm{h}$); the inequalities proved here are unit-independent.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Dimension.Constructions
import ChemLean.Kernel.Spectral

open Matrix
open scoped ComplexConjugate
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

namespace ChemLean.WeylHerm

variable {N : ℕ}

/-- The symmetric `ℂ`-linear map on `EuclideanSpace ℂ (Fin N)` attached to a Hermitian
matrix. -/
noncomputable def toSymm {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hA

/-- Zero-based eigenvalue sequence in decreasing order:
`lam hA i` is the `(i+1)`-th largest eigenvalue, i.e. the card's `E_{N-i}`. -/
noncomputable def lam {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : ℕ)
    (hi : i < N) : ℝ :=
  (toSymm hA).eigenvalues finrank_euclideanSpace_fin ⟨i, hi⟩

/-- Zero-based decreasing eigenvalue sequence, extended by `0` outside the valid range. -/
noncomputable def lamN {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : ℕ) : ℝ :=
  if h : i < N then lam hA i h else 0

lemma lamN_eq {A : Matrix (Fin N) (Fin N) ℂ} {hA : A.IsHermitian} {i : ℕ} (hi : i < N) :
    lamN hA i = lam hA i hi := by
  unfold lamN
  rw [dif_pos hi]

/-- The card's eigenvalue list `E_1 ≤ E_2 ≤ ⋯ ≤ E_N` (one-based, increasing):
`energy hA p = lam hA (N - p)` for `1 ≤ p ≤ N`, and `0` outside the valid range. -/
noncomputable def energy {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (p : ℕ) : ℝ :=
  lamN hA (N - p)

lemma energy_eq {A : Matrix (Fin N) (Fin N) ℂ} {hA : A.IsHermitian} {p : ℕ}
    (h1 : 1 ≤ p) (hN : p ≤ N) :
    energy hA p = lam hA (N - p) (by omega) := by
  unfold energy
  exact lamN_eq (by omega)

/-- `lam` is independent of the proof of the index bound. -/
lemma lam_congr {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {i j : ℕ} (hij : i = j) (hi : i < N) (hj : j < N) :
    lam hA i hi = lam hA j hj := by
  subst hij
  rfl

/-- The card's operator norm `‖H'‖_op = max(|E_1(H')|, |E_N(H')|)`. -/
noncomputable def opNorm {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) : ℝ :=
  max |energy hA 1| |energy hA N|

/-- The card's positive semidefiniteness: `H' ⪰ 0` means
`⟨ψ|H'|ψ⟩ ≥ 0` for every vector `ψ` (the value at `ψ = 0` is `0`). -/
def IsPosSemidef {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (Fin N), 0 ≤ (⟪ψ, B.toEuclideanLin ψ⟫_ℂ).re

/-- The card's negative semidefiniteness: `H' ⪯ 0` means
`⟨ψ|H'|ψ⟩ ≤ 0` for every vector `ψ`. -/
def IsNegSemidef {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (Fin N), (⟪ψ, B.toEuclideanLin ψ⟫_ℂ).re ≤ 0

/-- Energy convention for the ordered spectrum: Hartree atomic units, eigenvalues listed
increasingly and repeated according to algebraic multiplicity. -/
def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E_k"
    unit := "hartree (E_h)"
    reference := "eigenvalues of H0 + H', ordered increasingly, repeated by algebraic multiplicity" }

/-- The ordered spectrum of a Hermitian Hamiltonian as the shared kernel
`ChemLean.Kernel.SpectralModel`: the ground level is the smallest eigenvalue and the levels
above the dimension are padded with the largest eigenvalue. -/
noncomputable def spectralModel {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) : ChemLean.Kernel.SpectralModel where
  energy m := if h : m < N then lam hA (N - 1 - m) (by omega) else lam hA 0 (by omega)
  ground_le m := by
    have h0 : 0 < N := by omega
    rw [dif_pos h0]
    by_cases hm : m < N
    · rw [dif_pos hm]
      exact (toSymm hA).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [Fin.le_def]; omega)
    · rw [dif_neg hm]
      exact (toSymm hA).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [Fin.le_def]; omega)
  convention := energyConvention

/-- The `m`-th level of `spectralModel` below the dimension is the `(N-m)`-th largest
eigenvalue. -/
lemma spectralModel_energy_of_lt {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {m : ℕ} (hm : m < N) :
    (spectralModel hA hN).energy m = lam hA (N - 1 - m) (by omega) := by
  change (if h : m < N then lam hA (N - 1 - m) (by omega) else lam hA 0 (by omega)) = _
  rw [dif_pos hm]

end ChemLean.WeylHerm
