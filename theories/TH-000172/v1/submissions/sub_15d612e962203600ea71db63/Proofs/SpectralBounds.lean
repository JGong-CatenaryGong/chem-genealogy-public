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
import Definitions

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
