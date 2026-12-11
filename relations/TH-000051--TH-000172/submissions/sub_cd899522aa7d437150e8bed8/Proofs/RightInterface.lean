/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000172
  version: 1
  submission_id: sub_15d612e962203600ea71db63
  repo_commit: 3547ab4dccc1f337569f994636a4268a1831385c
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Dimension.Constructions
import ChemLean.Kernel.Spectral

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
/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172),
  spectral bounds.

  This module contains the analytic core of the proof:

  1. `inner_re_eq_sum` — expansion of the Rayleigh form in the eigenbasis;
  2. `repr_eq_zero_of_mem_span` — eigenvectors outside a subfamily span have zero
     coefficients;
  3. `inner_re_le_of_mem_span`, `inner_re_ge_of_mem_span`,
     `inner_re_lt_of_mem_span`, `inner_re_gt_of_mem_span` — Rayleigh-form bounds on
     spans of eigenvector subfamilies;
  4. `lam_le_of_forall_inner_le`, `le_lam_of_forall_inner_ge` — counting lemmas
     turning subspace Rayleigh bounds into eigenvalue bounds;
  5. `lam_add_le`, `lam_le_add` — Weyl's two inequalities in zero-based decreasing
     eigenvalue form.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
open Matrix
open scoped ComplexConjugate
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

namespace ChemLean.WeylHerm

lemma inner_re_eq_sum {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    (x : EuclideanSpace ℂ (Fin N)) :
    (⟪x, T x⟫_ℂ).re = ∑ i : Fin N, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  classical
  let b := hT.eigenvectorBasis hn
  have h1 : ⟪x, T x⟫_ℂ = ⟪b.repr x, b.repr (T x)⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map]
  rw [h1]
  have h2 : (b.repr (T x)).ofLp = fun i => (hT.eigenvalues hn i : ℂ) * (b.repr x).ofLp i := by
    ext i
    exact hT.eigenvectorBasis_apply_self_apply hn x i
  rw [PiLp.inner_apply]
  simp only [h2]
  simp only [RCLike.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma repr_eq_zero_of_mem_span {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {ι : Type*} (f : ι → Fin N) {x : EuclideanSpace ℂ (Fin N)}
    (hx : x ∈ Submodule.span ℂ (Set.range (fun k => hT.eigenvectorBasis hn (f k))))
    {i : Fin N} (hi : ∀ k, f k ≠ i) :
    (hT.eigenvectorBasis hn).repr x i = 0 := by
  classical
  refine Submodule.span_induction (p := fun y _ => (hT.eigenvectorBasis hn).repr y i = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨k, rfl⟩
    rw [OrthonormalBasis.repr_self]
    simp only [PiLp.ofLp_single, Pi.single_apply]
    rw [if_neg]
    intro h
    exact hi k h.symm
  · simp
  · intro u v _ _ hu hv
    simp only [map_add, WithLp.ofLp_add, Pi.add_apply, hu, hv, add_zero]
  · intro a u _ hu
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, hu, smul_zero]

lemma inner_re_le_of_mem_span {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {ι : Type*} [Fintype ι] (f : ι → Fin N) {c : ℝ}
    (hc : ∀ k, hT.eigenvalues hn (f k) ≤ c) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun k => hT.eigenvectorBasis hn (f k))),
      (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2 := by
  classical
  intro x hx
  rw [inner_re_eq_sum hT hn x]
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ∃ k, f k = i
  · obtain ⟨k, rfl⟩ := hi
    have hw : 0 ≤ ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := sq_nonneg _
    nlinarith [hc k]
  · have hz : (hT.eigenvectorBasis hn).repr x i = 0 :=
      repr_eq_zero_of_mem_span hT hn f hx (fun k h => hi ⟨k, h⟩)
    rw [hz]
    simp

lemma inner_re_ge_of_mem_span {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {ι : Type*} [Fintype ι] (f : ι → Fin N) {c : ℝ}
    (hc : ∀ k, c ≤ hT.eigenvalues hn (f k)) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun k => hT.eigenvectorBasis hn (f k))),
      c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  classical
  intro x hx
  rw [inner_re_eq_sum hT hn x]
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ∃ k, f k = i
  · obtain ⟨k, rfl⟩ := hi
    have hw : 0 ≤ ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := sq_nonneg _
    nlinarith [hc k]
  · have hz : (hT.eigenvectorBasis hn).repr x i = 0 :=
      repr_eq_zero_of_mem_span hT hn f hx (fun k h => hi ⟨k, h⟩)
    rw [hz]
    simp

/-- Strict upper bound on a span, when all eigenvalues on the index range are strictly below `c`. -/
lemma inner_re_lt_of_mem_span {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {ι : Type*} [Fintype ι] (f : ι → Fin N) {c : ℝ}
    (hc : ∀ k, hT.eigenvalues hn (f k) < c) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun k => hT.eigenvectorBasis hn (f k))), x ≠ 0 →
      (⟪x, T x⟫_ℂ).re < c * ‖x‖ ^ 2 := by
  classical
  intro x hx hxne
  have hexp := inner_re_eq_sum hT hn x
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hwne : (hT.eigenvectorBasis hn).repr x ≠ 0 := by
    intro h
    apply hxne
    calc x = (hT.eigenvectorBasis hn).repr.symm ((hT.eigenvectorBasis hn).repr x) :=
          (LinearIsometryEquiv.symm_apply_apply _ _).symm
      _ = 0 := by rw [h]; simp
  have hex : ∃ i, (hT.eigenvectorBasis hn).repr x i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hwne
    ext i
    exact hcon i
  obtain ⟨i, hi⟩ := hex
  have hmem : ∃ k, f k = i := by
    by_contra hcon
    exact hi (repr_eq_zero_of_mem_span hT hn f hx (fun k h => hcon ⟨k, h⟩))
  obtain ⟨k, rfl⟩ := hmem
  have hterm : hT.eigenvalues hn (f k) * ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 <
      c * ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := by
    have hpos : 0 < ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hi)
    have hprod : 0 < (c - hT.eigenvalues hn (f k)) *
        ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 :=
      mul_pos (by linarith [hc k]) hpos
    nlinarith
  have hsum : ∑ j : Fin N, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 <
      ∑ j : Fin N, c * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : ∃ k, f k = j
      · obtain ⟨k, rfl⟩ := hj
        have hw : 0 ≤ ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := sq_nonneg _
        nlinarith [hc k]
      · have hz : (hT.eigenvectorBasis hn).repr x j = 0 :=
          repr_eq_zero_of_mem_span hT hn f hx (fun k h => hj ⟨k, h⟩)
        rw [hz]
        simp
    · exact ⟨f k, Finset.mem_univ _, hterm⟩
  calc (⟪x, T x⟫_ℂ).re
      = ∑ j, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := hexp
    _ < ∑ j, c * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := hsum
    _ = c * ‖x‖ ^ 2 := by rw [hnorm, Finset.mul_sum]

/-- Strict lower bound on a span, when all eigenvalues on the index range are strictly above `c`. -/
lemma inner_re_gt_of_mem_span {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {ι : Type*} [Fintype ι] (f : ι → Fin N) {c : ℝ}
    (hc : ∀ k, c < hT.eigenvalues hn (f k)) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun k => hT.eigenvectorBasis hn (f k))), x ≠ 0 →
      c * ‖x‖ ^ 2 < (⟪x, T x⟫_ℂ).re := by
  classical
  intro x hx hxne
  have hexp := inner_re_eq_sum hT hn x
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin N, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hwne : (hT.eigenvectorBasis hn).repr x ≠ 0 := by
    intro h
    apply hxne
    calc x = (hT.eigenvectorBasis hn).repr.symm ((hT.eigenvectorBasis hn).repr x) :=
          (LinearIsometryEquiv.symm_apply_apply _ _).symm
      _ = 0 := by rw [h]; simp
  have hex : ∃ i, (hT.eigenvectorBasis hn).repr x i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hwne
    ext i
    exact hcon i
  obtain ⟨i, hi⟩ := hex
  have hmem : ∃ k, f k = i := by
    by_contra hcon
    exact hi (repr_eq_zero_of_mem_span hT hn f hx (fun k h => hcon ⟨k, h⟩))
  obtain ⟨k, rfl⟩ := hmem
  have hterm : c * ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 <
      hT.eigenvalues hn (f k) * ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := by
    have hpos : 0 < ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hi)
    have hprod : 0 < (hT.eigenvalues hn (f k) - c) *
        ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 :=
      mul_pos (by linarith [hc k]) hpos
    nlinarith
  have hsum : ∑ j : Fin N, c * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 <
      ∑ j : Fin N, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : ∃ k, f k = j
      · obtain ⟨k, rfl⟩ := hj
        have hw : 0 ≤ ‖(hT.eigenvectorBasis hn).repr x (f k)‖ ^ 2 := sq_nonneg _
        nlinarith [hc k]
      · have hz : (hT.eigenvectorBasis hn).repr x j = 0 :=
          repr_eq_zero_of_mem_span hT hn f hx (fun k h => hj ⟨k, h⟩)
        rw [hz]
        simp
    · exact ⟨f k, Finset.mem_univ _, hterm⟩
  calc c * ‖x‖ ^ 2
      = ∑ j, c * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by rw [hnorm, Finset.mul_sum]
    _ < ∑ j, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := hsum
    _ = (⟪x, T x⟫_ℂ).re := hexp.symm

/-- Counting lemma: a uniform upper bound on the Rayleigh form over an `m`-dimensional subspace
forces the `(N-m)`-th (zero-based) eigenvalue to be at most that bound. -/
lemma lam_le_of_forall_inner_le {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))} (hW : Module.finrank ℂ W = m) {c : ℝ}
    (hWc : ∀ x ∈ W, (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2) :
    hT.eigenvalues hn ⟨N - m, by omega⟩ ≤ c := by
  classical
  by_contra hcon
  push_neg at hcon
  let b := hT.eigenvectorBasis hn
  let f : Fin (N - m + 1) → Fin N := fun k => ⟨k.val, by omega⟩
  let S := Submodule.span ℂ (Set.range (fun k => b (f k)))
  have hli : LinearIndependent ℂ (fun k : Fin (N - m + 1) => b (f k)) := by
    apply b.orthonormal.linearIndependent.comp f
    intro a c h
    exact Fin.ext (by simp only [f, Fin.mk.injEq] at h; omega)
  have hSdim : Module.finrank ℂ S = N - m + 1 := by
    rw [finrank_span_eq_card hli]
    simp
  have hSbound : ∀ x ∈ S, x ≠ 0 → c * ‖x‖ ^ 2 < (⟪x, T x⟫_ℂ).re := by
    apply inner_re_gt_of_mem_span hT hn f
    intro k
    have hle : hT.eigenvalues hn ⟨N - m, by omega⟩ ≤ hT.eigenvalues hn (f k) :=
      hT.eigenvalues_antitone hn (by simp only [f, Fin.le_def]; omega)
    linarith
  have hdim : 0 < Module.finrank ℂ ↥(W ⊓ S) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W S
    have hsup : Module.finrank ℂ ↥(W ⊔ S) ≤ N := by
      calc Module.finrank ℂ ↥(W ⊔ S) ≤ Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    rw [hW, hSdim] at h
    omega
  haveI : Nontrivial ↥(W ⊓ S) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨x, hxWS⟩, hx0⟩ := exists_ne (0 : ↥(W ⊓ S))
  have hxne : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have h1 : (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2 := hWc x hxWS.1
  have h2 : c * ‖x‖ ^ 2 < (⟪x, T x⟫_ℂ).re := hSbound x hxWS.2 hxne
  linarith

/-- Counting lemma: a uniform lower bound on the Rayleigh form over an `m`-dimensional subspace
forces the `(m-1)`-th (zero-based) eigenvalue to be at least that bound. -/
lemma le_lam_of_forall_inner_ge {T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N)
    {m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))} (hW : Module.finrank ℂ W = m) {c : ℝ}
    (hWc : ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) :
    c ≤ hT.eigenvalues hn ⟨m - 1, by omega⟩ := by
  classical
  by_contra hcon
  push_neg at hcon
  let b := hT.eigenvectorBasis hn
  let f : Fin (N - m + 1) → Fin N := fun k => ⟨m - 1 + k.val, by omega⟩
  let S := Submodule.span ℂ (Set.range (fun k => b (f k)))
  have hli : LinearIndependent ℂ (fun k : Fin (N - m + 1) => b (f k)) := by
    apply b.orthonormal.linearIndependent.comp f
    intro a c h
    exact Fin.ext (by simp only [f, Fin.mk.injEq] at h; omega)
  have hSdim : Module.finrank ℂ S = N - m + 1 := by
    rw [finrank_span_eq_card hli]
    simp
  have hSbound : ∀ x ∈ S, x ≠ 0 → (⟪x, T x⟫_ℂ).re < c * ‖x‖ ^ 2 := by
    apply inner_re_lt_of_mem_span hT hn f
    intro k
    have hle : hT.eigenvalues hn (f k) ≤ hT.eigenvalues hn ⟨m - 1, by omega⟩ :=
      hT.eigenvalues_antitone hn (by simp only [f, Fin.le_def]; omega)
    linarith
  have hdim : 0 < Module.finrank ℂ ↥(W ⊓ S) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W S
    have hsup : Module.finrank ℂ ↥(W ⊔ S) ≤ N := by
      calc Module.finrank ℂ ↥(W ⊔ S) ≤ Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    rw [hW, hSdim] at h
    omega
  haveI : Nontrivial ↥(W ⊓ S) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨x, hxWS⟩, hx0⟩ := exists_ne (0 : ↥(W ⊓ S))
  have hxne : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have h1 : c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := hWc x hxWS.1
  have h2 : (⟪x, T x⟫_ℂ).re < c * ‖x‖ ^ 2 := hSbound x hxWS.2 hxne
  linarith

/-- Inner product of `x` with `(A+B) x` splits into the `A` and `B` contributions. -/
lemma inner_add_mulVec {A B : Matrix (Fin N) (Fin N) ℂ} (x : EuclideanSpace ℂ (Fin N)) :
    (⟪x, (A + B).toEuclideanLin x⟫_ℂ).re =
      (⟪x, A.toEuclideanLin x⟫_ℂ).re + (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
  rw [show (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x by
    simp [Matrix.toEuclideanLin]]
  simp [inner_add_right]

/-- Weyl upper inequality in zero-based decreasing eigenvalue form:
`λ_{i+j}(A+B) ≤ λ_i(A) + λ_j(B)` for `i + j ≤ N - 1`. -/
theorem lam_add_le {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i + j ≤ N - 1) :
    lam (hA.add hB) (i + j) (by omega) ≤ lam hA i hi + lam hB j hj := by
  classical
  let fA : Fin (N - i) → Fin N := fun k => ⟨i + k.val, by omega⟩
  let fB : Fin (N - j) → Fin N := fun k => ⟨j + k.val, by omega⟩
  let UA := Submodule.span ℂ (Set.range (fun k : Fin (N - i) =>
    (toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin (fA k)))
  let UB := Submodule.span ℂ (Set.range (fun k : Fin (N - j) =>
    (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin (fB k)))
  have hUA : ∀ x ∈ UA, (⟪x, A.toEuclideanLin x⟫_ℂ).re ≤ lam hA i hi * ‖x‖ ^ 2 := by
    apply inner_re_le_of_mem_span (toSymm hA) finrank_euclideanSpace_fin fA
    intro k
    have hle : (toSymm hA).eigenvalues finrank_euclideanSpace_fin (fA k) ≤
        (toSymm hA).eigenvalues finrank_euclideanSpace_fin ⟨i, hi⟩ :=
      (toSymm hA).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [fA, Fin.le_def]; omega)
    exact hle
  have hUB : ∀ x ∈ UB, (⟪x, B.toEuclideanLin x⟫_ℂ).re ≤ lam hB j hj * ‖x‖ ^ 2 := by
    apply inner_re_le_of_mem_span (toSymm hB) finrank_euclideanSpace_fin fB
    intro k
    have hle : (toSymm hB).eigenvalues finrank_euclideanSpace_fin (fB k) ≤
        (toSymm hB).eigenvalues finrank_euclideanSpace_fin ⟨j, hj⟩ :=
      (toSymm hB).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [fB, Fin.le_def]; omega)
    exact hle
  have hliA : LinearIndependent ℂ (fun k : Fin (N - i) =>
      (toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin (fA k)) := by
    apply ((toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.linearIndependent.comp fA
    intro a c h
    exact Fin.ext (by simp only [fA, Fin.mk.injEq] at h; omega)
  have hliB : LinearIndependent ℂ (fun k : Fin (N - j) =>
      (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin (fB k)) := by
    apply ((toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.linearIndependent.comp fB
    intro a c h
    exact Fin.ext (by simp only [fB, Fin.mk.injEq] at h; omega)
  have hUAdim : Module.finrank ℂ UA = N - i := by
    rw [finrank_span_eq_card hliA]
    simp
  have hUBdim : Module.finrank ℂ UB = N - j := by
    rw [finrank_span_eq_card hliB]
    simp
  have hdim : 0 < Module.finrank ℂ ↥(UA ⊓ UB) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    have hsup : Module.finrank ℂ ↥(UA ⊔ UB) ≤ N := by
      calc Module.finrank ℂ ↥(UA ⊔ UB) ≤
            Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    rw [hUAdim, hUBdim] at h
    omega
  have hWc : ∀ x ∈ UA ⊓ UB,
      (⟪x, (A + B).toEuclideanLin x⟫_ℂ).re ≤ (lam hA i hi + lam hB j hj) * ‖x‖ ^ 2 := by
    intro x hx
    have h1 := hUA x hx.1
    have h2 := hUB x hx.2
    have hsum := inner_add_mulVec (A := A) (B := B) x
    calc (⟪x, (A + B).toEuclideanLin x⟫_ℂ).re
        = (⟪x, A.toEuclideanLin x⟫_ℂ).re + (⟪x, B.toEuclideanLin x⟫_ℂ).re := hsum
      _ ≤ lam hA i hi * ‖x‖ ^ 2 + lam hB j hj * ‖x‖ ^ 2 := add_le_add h1 h2
      _ = (lam hA i hi + lam hB j hj) * ‖x‖ ^ 2 := by ring
  have hm : 0 < Module.finrank ℂ ↥(UA ⊓ UB) := hdim
  have hmN : Module.finrank ℂ ↥(UA ⊓ UB) ≤ N := by
    calc Module.finrank ℂ ↥(UA ⊓ UB) ≤ Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
          Submodule.finrank_mono le_top
      _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
  have hkey := lam_le_of_forall_inner_le (toSymm (hA.add hB)) finrank_euclideanSpace_fin
    hm hmN (rfl : Module.finrank ℂ ↥(UA ⊓ UB) = Module.finrank ℂ ↥(UA ⊓ UB)) hWc
  have hanti : (toSymm (hA.add hB)).eigenvalues finrank_euclideanSpace_fin ⟨i + j, by omega⟩ ≤
      (toSymm (hA.add hB)).eigenvalues finrank_euclideanSpace_fin
        ⟨N - Module.finrank ℂ ↥(UA ⊓ UB), by omega⟩ := by
    apply (toSymm (hA.add hB)).eigenvalues_antitone finrank_euclideanSpace_fin
    simp only [Fin.le_def]
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    rw [hUAdim, hUBdim] at h
    have hsup : Module.finrank ℂ ↥(UA ⊔ UB) ≤ N := by
      calc Module.finrank ℂ ↥(UA ⊔ UB) ≤
            Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    omega
  exact le_trans hanti hkey

/-- Weyl lower inequality in zero-based decreasing eigenvalue form:
`λ_i(A) + λ_j(B) ≤ λ_{i+j+1-N}(A+B)` for `N - 1 ≤ i + j`. -/
theorem lam_le_add {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : ℕ) (hi : i < N) (hj : j < N) (hij : N - 1 ≤ i + j) :
    lam hA i hi + lam hB j hj ≤ lam (hA.add hB) (i + j + 1 - N) (by omega) := by
  classical
  let fA : Fin (i + 1) → Fin N := fun k => ⟨k.val, by omega⟩
  let fB : Fin (j + 1) → Fin N := fun k => ⟨k.val, by omega⟩
  let UA := Submodule.span ℂ (Set.range (fun k : Fin (i + 1) =>
    (toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin (fA k)))
  let UB := Submodule.span ℂ (Set.range (fun k : Fin (j + 1) =>
    (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin (fB k)))
  have hUA : ∀ x ∈ UA, lam hA i hi * ‖x‖ ^ 2 ≤ (⟪x, A.toEuclideanLin x⟫_ℂ).re := by
    apply inner_re_ge_of_mem_span (toSymm hA) finrank_euclideanSpace_fin fA
    intro k
    have hle : (toSymm hA).eigenvalues finrank_euclideanSpace_fin ⟨i, hi⟩ ≤
        (toSymm hA).eigenvalues finrank_euclideanSpace_fin (fA k) :=
      (toSymm hA).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [fA, Fin.le_def]; omega)
    exact hle
  have hUB : ∀ x ∈ UB, lam hB j hj * ‖x‖ ^ 2 ≤ (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
    apply inner_re_ge_of_mem_span (toSymm hB) finrank_euclideanSpace_fin fB
    intro k
    have hle : (toSymm hB).eigenvalues finrank_euclideanSpace_fin ⟨j, hj⟩ ≤
        (toSymm hB).eigenvalues finrank_euclideanSpace_fin (fB k) :=
      (toSymm hB).eigenvalues_antitone finrank_euclideanSpace_fin
        (by simp only [fB, Fin.le_def]; omega)
    exact hle
  have hliA : LinearIndependent ℂ (fun k : Fin (i + 1) =>
      (toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin (fA k)) := by
    apply ((toSymm hA).eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.linearIndependent.comp fA
    intro a c h
    exact Fin.ext (by simp only [fA, Fin.mk.injEq] at h; omega)
  have hliB : LinearIndependent ℂ (fun k : Fin (j + 1) =>
      (toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin (fB k)) := by
    apply ((toSymm hB).eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.linearIndependent.comp fB
    intro a c h
    exact Fin.ext (by simp only [fB, Fin.mk.injEq] at h; omega)
  have hUAdim : Module.finrank ℂ UA = i + 1 := by
    rw [finrank_span_eq_card hliA]
    simp
  have hUBdim : Module.finrank ℂ UB = j + 1 := by
    rw [finrank_span_eq_card hliB]
    simp
  have hdim : 0 < Module.finrank ℂ ↥(UA ⊓ UB) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    have hsup : Module.finrank ℂ ↥(UA ⊔ UB) ≤ N := by
      calc Module.finrank ℂ ↥(UA ⊔ UB) ≤
            Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    rw [hUAdim, hUBdim] at h
    omega
  have hWc : ∀ x ∈ UA ⊓ UB,
      (lam hA i hi + lam hB j hj) * ‖x‖ ^ 2 ≤ (⟪x, (A + B).toEuclideanLin x⟫_ℂ).re := by
    intro x hx
    have h1 := hUA x hx.1
    have h2 := hUB x hx.2
    have hsum := inner_add_mulVec (A := A) (B := B) x
    calc (lam hA i hi + lam hB j hj) * ‖x‖ ^ 2
        = lam hA i hi * ‖x‖ ^ 2 + lam hB j hj * ‖x‖ ^ 2 := by ring
      _ ≤ (⟪x, A.toEuclideanLin x⟫_ℂ).re + (⟪x, B.toEuclideanLin x⟫_ℂ).re := add_le_add h1 h2
      _ = (⟪x, (A + B).toEuclideanLin x⟫_ℂ).re := hsum.symm
  have hm : 0 < Module.finrank ℂ ↥(UA ⊓ UB) := hdim
  have hmN : Module.finrank ℂ ↥(UA ⊓ UB) ≤ N := by
    calc Module.finrank ℂ ↥(UA ⊓ UB) ≤ Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
          Submodule.finrank_mono le_top
      _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
  have hkey := le_lam_of_forall_inner_ge (toSymm (hA.add hB)) finrank_euclideanSpace_fin
    hm hmN (rfl : Module.finrank ℂ ↥(UA ⊓ UB) = Module.finrank ℂ ↥(UA ⊓ UB)) hWc
  have hanti : (toSymm (hA.add hB)).eigenvalues finrank_euclideanSpace_fin
        ⟨Module.finrank ℂ ↥(UA ⊓ UB) - 1, by omega⟩ ≤
      (toSymm (hA.add hB)).eigenvalues finrank_euclideanSpace_fin
        ⟨i + j + 1 - N, by omega⟩ := by
    apply (toSymm (hA.add hB)).eigenvalues_antitone finrank_euclideanSpace_fin
    simp only [Fin.le_def]
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    rw [hUAdim, hUBdim] at h
    have hsup : Module.finrank ℂ ↥(UA ⊔ UB) ≤ N := by
      calc Module.finrank ℂ ↥(UA ⊔ UB) ≤
            Module.finrank ℂ ↥(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            Submodule.finrank_mono le_top
        _ = N := by rw [finrank_top, finrank_euclideanSpace_fin]
    omega
  exact le_trans hkey hanti

end ChemLean.WeylHerm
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
/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172), statements.

  The card-facing results (all for Hermitian `N × N` matrices over `ℂ`, with the
  eigenvalues `E_1 ≤ E_2 ≤ ⋯ ≤ E_N` listed increasingly and repeated by algebraic
  multiplicity):

  * `weyl_upper` — card inequality (i):
    if `p + q ≤ N + 1`, then `E_p(H₀) + E_q(H') ≤ E_{p+q-1}(H₀+H')`;
  * `weyl_lower` — card inequality (ii):
    if `p + q ≥ N + 1`, then `E_{p+q-N}(H₀+H') ≤ E_p(H₀) + E_q(H')`;
  * `weyl_ground`, `weyl_top` — the card's endpoint bounds
    `E_1(H₀+H') ≥ E_1(H₀)+E_1(H')` and `E_N(H₀+H') ≤ E_N(H₀)+E_N(H')`;
  * `weyl_psd`, `weyl_nsd` — monotonicity under a semidefinite perturbation
    (`H' ⪰ 0` increases every `E_k`, `H' ⪯ 0` decreases every `E_k`);
  * `weyl_norm` — Lipschitz spectral stability
    `|E_k(H₀+H') - E_k(H₀)| ≤ max(|E_1(H')|, |E_N(H')|)`.

  Non-triviality checks: `OneDim.psd_witness_ineq` instantiates `weyl_psd` on a
  concrete one-dimensional model (with `E_1` computed by `lam_one`), and
  `OneDim.nsd_counterexample` shows that the monotonicity conclusion fails for a
  negative perturbation, so the semidefiniteness hypothesis is not vacuous.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
open Matrix
open scoped ComplexConjugate
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

namespace ChemLean.WeylHerm

variable {N : ℕ}

/-- **Weyl inequality (i)**: if `p + q ≤ N + 1`, then
`E_p(H₀) + E_q(H') ≤ E_{p+q-1}(H₀+H')`. -/
theorem weyl_upper {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hpq : p + q ≤ N + 1) :
    energy hA p + energy hB q ≤ energy (hA.add hB) (p + q - 1) := by
  rw [energy_eq hp1 hpN, energy_eq hq1 hqN,
    energy_eq (show 1 ≤ p + q - 1 by omega) (show p + q - 1 ≤ N by omega)]
  have hi : N - p < N := by omega
  have hj : N - q < N := by omega
  have hij : N - 1 ≤ (N - p) + (N - q) := by omega
  have hcore := lam_le_add hA hB (N - p) (N - q) hi hj hij
  have heq : lam (hA.add hB) ((N - p) + (N - q) + 1 - N) (by omega) =
      lam (hA.add hB) (N - (p + q - 1)) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  exact heq ▸ hcore

/-- **Weyl inequality (ii)**: if `p + q ≥ N + 1`, then
`E_{p+q-N}(H₀+H') ≤ E_p(H₀) + E_q(H')`. -/
theorem weyl_lower {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hpq : N + 1 ≤ p + q) :
    energy (hA.add hB) (p + q - N) ≤ energy hA p + energy hB q := by
  rw [energy_eq hp1 hpN, energy_eq hq1 hqN,
    energy_eq (show 1 ≤ p + q - N by omega) (show p + q - N ≤ N by omega)]
  have hi : N - p < N := by omega
  have hj : N - q < N := by omega
  have hij : (N - p) + (N - q) ≤ N - 1 := by omega
  have hcore := lam_add_le hA hB (N - p) (N - q) hi hj hij
  have heq : lam (hA.add hB) ((N - p) + (N - q)) (by omega) =
      lam (hA.add hB) (N - (p + q - N)) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  exact heq ▸ hcore

/-- **Ground-state bound**: `E_1(H₀+H') ≥ E_1(H₀) + E_1(H')`. -/
theorem weyl_ground {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) :
    energy (hA.add hB) 1 ≥ energy hA 1 + energy hB 1 := by
  have h := weyl_upper hA hB (N := N) (p := 1) (q := 1) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simpa using h

/-- **Top-state bound**: `E_N(H₀+H') ≤ E_N(H₀) + E_N(H')`. -/
theorem weyl_top {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) :
    energy (hA.add hB) N ≤ energy hA N + energy hB N := by
  have h := weyl_lower hA hB (N := N) (p := N) (q := N) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simpa using h

/-- **Positive perturbation**: if `H' ⪰ 0`, then `E_k(H₀+H') ≥ E_k(H₀)`. -/
theorem weyl_psd {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBpsd : IsPosSemidef B) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    energy hA k ≤ energy (hA.add hB) k := by
  have hN : 1 ≤ N := by omega
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hj : N - 1 < N := by omega
  have hcore := lam_le_add hA hB (N - k) (N - 1) hi hj (by omega)
  have heq : lam (hA.add hB) ((N - k) + (N - 1) + 1 - N) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq] at hcore
  have hnn := lam_last_nonneg hB hBpsd hN
  linarith

/-- **Negative perturbation**: if `H' ⪯ 0`, then `E_k(H₀+H') ≤ E_k(H₀)`. -/
theorem weyl_nsd {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBnsd : IsNegSemidef B) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    energy (hA.add hB) k ≤ energy hA k := by
  have hN : 1 ≤ N := by omega
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hj : (0 : ℕ) < N := by omega
  have hcore := lam_add_le hA hB (N - k) 0 hi hj (by omega)
  have heq : lam (hA.add hB) ((N - k) + 0) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq] at hcore
  have hnp := lam_first_nonpos hB hBnsd hN
  linarith

/-- If `a ≤ d ≤ b`, then `|d| ≤ max |a| |b|`. -/
lemma abs_le_max_abs_of_le {a b d : ℝ} (h1 : a ≤ d) (h2 : d ≤ b) :
    |d| ≤ max |a| |b| := by
  apply abs_le.mpr
  constructor
  · calc -max |a| |b| ≤ -|a| := by linarith [le_max_left |a| |b|]
      _ ≤ a := neg_abs_le a
      _ ≤ d := h1
  · calc d ≤ b := h2
      _ ≤ |b| := le_abs_self b
      _ ≤ max |a| |b| := le_max_right _ _

/-- **Lipschitz spectral stability**: `|E_k(H₀+H') − E_k(H₀)| ≤ ‖H'‖_op` with
`‖H'‖_op = max(|E_1(H')|, |E_N(H')|)`. -/
theorem weyl_norm {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : 1 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    |energy (hA.add hB) k - energy hA k| ≤ opNorm hB := by
  rw [energy_eq hk1 hkN, energy_eq hk1 hkN]
  have hi : N - k < N := by omega
  have hupp := lam_add_le hA hB (N - k) 0 hi (by omega) (by omega)
  have heq1 : lam (hA.add hB) ((N - k) + 0) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq1] at hupp
  have hlow := lam_le_add hA hB (N - k) (N - 1) hi (by omega) (by omega)
  have heq2 : lam (hA.add hB) ((N - k) + (N - 1) + 1 - N) (by omega) =
      lam (hA.add hB) (N - k) (by omega) :=
    lam_congr (hA.add hB) (by omega) _ _
  rw [heq2] at hlow
  have hopen : opNorm hB = max |lam hB (N - 1) (by omega)| |lam hB 0 (by omega)| := by
    unfold opNorm
    rw [energy_eq (show 1 ≤ 1 by omega) (by omega),
      energy_eq (show 1 ≤ N by omega) (by omega)]
    simp only [Nat.sub_self]
  rw [hopen]
  apply abs_le_max_abs_of_le <;> linarith

namespace OneDim

/-- Concrete instance of `weyl_psd` in one dimension:
`E_1(mat 0) ≤ E_1(mat 0 + mat 1)`. -/
theorem psd_witness_ineq :
    energy (mat_hermitian (0 : ℝ)) 1 ≤
      energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ))) 1 :=
  weyl_psd (mat_hermitian (0 : ℝ)) (mat_hermitian (1 : ℝ))
    (isPosSemidef_mat (by norm_num)) (by norm_num) (by norm_num)

/-- The two ends of `psd_witness_ineq` evaluate to `0` and `1`. -/
theorem psd_witness_values :
    energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ))) 1 = 1 ∧
      energy (mat_hermitian (0 : ℝ)) 1 = 0 := by
  constructor
  · rw [energy_congr ((mat_hermitian (0 : ℝ)).add (mat_hermitian (1 : ℝ)))
      (mat_hermitian (1 : ℝ)) (by ext i j; fin_cases i; fin_cases j; simp [mat]) 1]
    exact energy_mat 1
  · exact energy_mat 0

/-- The PSD hypothesis is not redundant: `mat (-1)` is not positive semidefinite and
the monotonicity conclusion fails for it. -/
theorem nsd_counterexample :
    ¬ IsPosSemidef (mat (-1 : ℝ)) ∧
      energy ((mat_hermitian (0 : ℝ)).add (mat_hermitian (-1 : ℝ))) 1 <
        energy (mat_hermitian (0 : ℝ)) 1 := by
  constructor
  · exact not_isPosSemidef_mat (by norm_num)
  · rw [energy_congr ((mat_hermitian (0 : ℝ)).add (mat_hermitian (-1 : ℝ)))
      (mat_hermitian (-1 : ℝ)) (by ext i j; fin_cases i; fin_cases j; simp [mat]) 1,
      energy_mat (-1), energy_mat 0]
    norm_num

end OneDim


end ChemLean.WeylHerm