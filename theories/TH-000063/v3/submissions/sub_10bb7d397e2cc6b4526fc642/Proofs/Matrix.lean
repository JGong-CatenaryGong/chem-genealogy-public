/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proofs module: matrix algebra of the block-separated secular problem.

  For a matrix `M` that is block diagonal with respect to a symmetry label `b : ι → σ`
  (i.e. no matrix elements between different irreducible representations) we prove that:

  * `mulVec_eq_sum_block` — the `i`-th entry of `M *ᵥ c` only receives contributions from the
    block of `i`;
  * `blockSub_mulVec_eq` — the reduced block matrix acts on the restricted vector exactly as
    the full matrix acts;
  * `genEigen_full_to_block` / `genEigen_block_to_full` — generalized eigenpairs of the full
    pencil and of the symmetry blocks correspond to each other;
  * `genEigen_iff_exists_block` — the full generalized eigenvalue problem `H C = S C E` can be
    solved separately within each symmetry block;
  * `genEigen_block_components` — every block component of a full eigenvector is either zero
    or an eigenvector of that block with the same eigenvalue (definite symmetry label);
  * `genEigen_congruence` — the generalized spectrum is invariant under an invertible change
    of basis, so the symmetry-adapted basis changes only the representation of the problem.
-/
import Definitions

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators

namespace SYMBLK

open Matrix

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-! ## Block structure of matrix-vector multiplication -/

/-- In a block-diagonal matrix, the `i`-th entry of `M *ᵥ c` receives contributions only from
the symmetry block of `i`. -/
theorem mulVec_eq_sum_block (b : ι → σ) {M : Matrix ι ι ℝ} (hM : IsBlockDiagonal b M)
    (c : ι → ℝ) (i : ι) :
    (M *ᵥ c) i = ∑ j : {j // b j = b i}, M i j.1 * c j.1 := by
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row]
  have hsub : (∑ j : {j // b j = b i}, M i j.1 * c j.1)
      = ∑ j ∈ Finset.univ.filter (fun j => b j = b i), M i j * c j := by
    exact (Finset.sum_subtype (p := fun j => b j = b i)
      (Finset.univ.filter (fun j => b j = b i)) (fun x => by simp)
      (fun j => M i j * c j)).symm
  rw [hsub]
  exact (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hbj : b i ≠ b j := fun h => hj h.symm
    rw [hM i j hbj, zero_mul])).symm

/-- The reduced block matrix of `M` acts on the restricted vector exactly as the full matrix
`M` acts on the full vector. -/
theorem blockSub_mulVec_eq (b : ι → σ) {M : Matrix ι ι ℝ} (hM : IsBlockDiagonal b M)
    (c : ι → ℝ) (s : σ) (i : {i // b i = s}) :
    (blockSub b M s *ᵥ (fun j => c j.1)) i = (M *ᵥ c) i.1 := by
  rw [Matrix.mulVec_apply, dotProduct, mulVec_eq_sum_block b hM c i.1]
  have hi : b i.1 = s := i.2
  rw [hi]
  rfl

/-- Embed a vector of the symmetry block `s` into the full coefficient space, extending it by
zero on all other blocks. -/
noncomputable def blockEmbed (b : ι → σ) (s : σ) (cs : {i // b i = s} → ℝ) : ι → ℝ :=
  fun i => if h : b i = s then cs ⟨i, h⟩ else 0

@[simp] lemma blockEmbed_apply_same (b : ι → σ) (s : σ) (cs : {i // b i = s} → ℝ)
    {i : ι} (h : b i = s) : blockEmbed b s cs i = cs ⟨i, h⟩ := by
  simp [blockEmbed, h]

lemma blockEmbed_apply_of_ne (b : ι → σ) (s : σ) (cs : {i // b i = s} → ℝ)
    {i : ι} (h : b i ≠ s) : blockEmbed b s cs i = 0 := by
  simp [blockEmbed, h]

lemma blockEmbed_restrict (b : ι → σ) (s : σ) (cs : {i // b i = s} → ℝ) :
    (fun j => blockEmbed b s cs j.1) = cs := by
  funext j
  simp [blockEmbed, j.2]

/-- A block-diagonal matrix acts blockwise: the image of a vector supported on block `s` is
supported on block `s` and is given by the reduced block matrix. -/
theorem block_mulVec_eq (b : ι → σ) {M : Matrix ι ι ℝ} (hM : IsBlockDiagonal b M)
    (s : σ) (cs : {i // b i = s} → ℝ) :
    M *ᵥ (blockEmbed b s cs) = blockEmbed b s (blockSub b M s *ᵥ cs) := by
  funext i
  by_cases hi : b i = s
  · have h := blockSub_mulVec_eq b hM (blockEmbed b s cs) s ⟨i, hi⟩
    rw [blockEmbed_restrict] at h
    rw [← h]
    simp [blockEmbed, hi]
  · have hleft : (M *ᵥ blockEmbed b s cs) i = 0 := by
      rw [Matrix.mulVec_apply, dotProduct]
      simp only [Matrix.row]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : b j = s
      · have hbij : b i ≠ b j := by
          rw [hj]
          exact hi
        rw [hM i j hbij, zero_mul]
      · rw [blockEmbed_apply_of_ne b s cs hj, mul_zero]
    rw [hleft]
    exact (blockEmbed_apply_of_ne b s _ hi).symm

/-! ## Decoupling of the generalized eigenvalue problem -/

/-- **Solving separately within each block (extension).** A generalized eigenpair of a
reduced symmetry block extends by zeros to a generalized eigenpair of the full pencil. -/
theorem genEigen_block_to_full (b : ι → σ) {H S : Matrix ι ι ℝ}
    (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S)
    {s : σ} {cs : {i // b i = s} → ℝ} {μ : ℝ}
    (h : IsGenEigenpair (blockSub b H s) (blockSub b S s) cs μ) :
    IsGenEigenpair H S (blockEmbed b s cs) μ := by
  refine ⟨?_, ?_⟩
  · rw [block_mulVec_eq b hH, block_mulVec_eq b hS, h.1]
    funext i
    by_cases hi : b i = s <;> simp [blockEmbed, hi]
  · intro hzero
    apply h.2
    funext j
    have hj := congrFun hzero j.1
    rwa [blockEmbed_apply_same b s cs j.2] at hj

/-- **Solving separately within each block (restriction).** Every generalized eigenpair of
the full pencil restricts to a generalized eigenpair of the symmetry block of any nonzero
coefficient. -/
theorem genEigen_full_to_block (b : ι → σ) {H S : Matrix ι ι ℝ}
    (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S)
    {c : ι → ℝ} {μ : ℝ} (h : IsGenEigenpair H S c μ) :
    ∃ s : σ, IsGenEigenpair (blockSub b H s) (blockSub b S s) (fun j => c j.1) μ := by
  obtain ⟨hEq, hne⟩ := h
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext hcon)
  obtain ⟨i, hi⟩ := hex
  refine ⟨b i, ?_, ?_⟩
  · funext j
    rw [Pi.smul_apply, blockSub_mulVec_eq b hH, blockSub_mulVec_eq b hS]
    have hj := congrFun hEq j.1
    simpa using hj
  · intro hzero
    have hci : c i = 0 := by
      have := congrFun hzero ⟨i, rfl⟩
      simpa using this
    exact hi hci

/-- **Block decoupling of the secular problem.** The generalized eigenvalue problem
`H C = S C E` has a solution with eigenvalue `μ` if and only if some symmetry block has a
solution with the same eigenvalue. The problem therefore decomposes into independent secular
equations of smaller size, one per irreducible representation. -/
theorem genEigen_iff_exists_block (b : ι → σ) {H S : Matrix ι ι ℝ}
    (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S) (μ : ℝ) :
    (∃ c : ι → ℝ, IsGenEigenpair H S c μ) ↔
      ∃ s : σ, ∃ cs : {i // b i = s} → ℝ,
        IsGenEigenpair (blockSub b H s) (blockSub b S s) cs μ := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨s, hs⟩ := genEigen_full_to_block b hH hS hc
    exact ⟨s, (fun j => c j.1), hs⟩
  · rintro ⟨s, cs, hcs⟩
    exact ⟨blockEmbed b s cs, genEigen_block_to_full b hH hS hcs⟩

/-- **Definite symmetry labels.** Every block component of a full generalized eigenvector is
either zero or a generalized eigenvector of that symmetry block with the same eigenvalue: a
computed molecular orbital decomposes into components of definite irreducible-representation
label. -/
theorem genEigen_block_components (b : ι → σ) {H S : Matrix ι ι ℝ}
    (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S)
    {c : ι → ℝ} {μ : ℝ} (h : IsGenEigenpair H S c μ) :
    ∀ s : σ, (fun j : {i // b i = s} => c j.1) = 0 ∨
      IsGenEigenpair (blockSub b H s) (blockSub b S s) (fun j => c j.1) μ := by
  intro s
  by_cases hs : (fun j : {i // b i = s} => c j.1) = 0
  · exact Or.inl hs
  · refine Or.inr ⟨?_, hs⟩
    funext j
    rw [Pi.smul_apply, blockSub_mulVec_eq b hH, blockSub_mulVec_eq b hS]
    have hj := congrFun h.1 j.1
    simpa using hj

/-! ## Invariance of the generalized spectrum under a change of basis -/

/-- A congruence of a matrix by an invertible change of basis acts on coefficient vectors as
`Tᵀ *ᵥ (H *ᵥ (T *ᵥ c))`. This is the operator-level content of a symmetry-adapted basis
change. -/
lemma mulVec_congruence (H T : Matrix ι ι ℝ) (c : ι → ℝ) :
    (Tᵀ * H * T) *ᵥ c = Tᵀ *ᵥ (H *ᵥ (T *ᵥ c)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **Basis-change invariance of the generalized spectrum.** For a change of basis with
invertible matrix `T` (inverse `T'`), the pencil `(H, S)` becomes `(Tᵀ H T, Tᵀ S T)` and
generalized eigenpairs correspond by `c ↦ T c`. Hence a symmetry-adapted basis changes only
the representation of the problem: without further truncation the complete set of eigenvalues
(and therefore energies) is unchanged. -/
theorem genEigen_congruence {H S T T' : Matrix ι ι ℝ}
    (hTT' : T * T' = 1) (hT'T : T' * T = 1) (c : ι → ℝ) (μ : ℝ) :
    IsGenEigenpair (Tᵀ * H * T) (Tᵀ * S * T) c μ ↔
      IsGenEigenpair H S (T *ᵥ c) μ := by
  have hTmul : ∀ w : ι → ℝ, T'ᵀ *ᵥ (Tᵀ *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul T T', hTT', Matrix.transpose_one,
      Matrix.one_mulVec]
  constructor
  · rintro ⟨hEq, hne⟩
    refine ⟨?_, ?_⟩
    · have hT : Tᵀ *ᵥ (H *ᵥ (T *ᵥ c)) = μ • (Tᵀ *ᵥ (S *ᵥ (T *ᵥ c))) := by
        rw [mulVec_congruence H T c, mulVec_congruence S T c] at hEq
        exact hEq
      have h := congrArg (fun v => T'ᵀ *ᵥ v) hT
      rwa [Matrix.mulVec_smul, hTmul, hTmul] at h
    · intro hc
      apply hne
      rw [← Matrix.one_mulVec c, ← hT'T, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
  · rintro ⟨hEq, hne⟩
    refine ⟨?_, ?_⟩
    · rw [mulVec_congruence H T c, mulVec_congruence S T c]
      have h := congrArg (fun v => Tᵀ *ᵥ v) hEq
      rwa [Matrix.mulVec_smul] at h
    · intro hc
      apply hne
      rw [hc, Matrix.mulVec_zero]

end SYMBLK
