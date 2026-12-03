/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Statements module: the results claimed by the Theory Card.

  Theory Card (statement_en). Let $\\hat H$ be invariant under every operation of a finite
  point group, and let symmetry-adapted functions $\\chi_{\\mu}^{\\Gamma}$ transform as
  irreducible representation Γ. For $\\Gamma \\ne \\Gamma'$,
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\hat H | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$ and
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$. Consequently the
  generalized eigenvalue problem $H C = S C E$ has no matrix elements between different
  irreducible representations and can be solved separately within each block. A
  symmetry-adapted basis changes only the representation of the problem: with no further
  truncation, the complete set of eigenvalues and energies is unchanged.

  Results exposed here:
  * `selection_rule_no_cross_matrix_elements` — Schur's lemma: an invariant operator has
    vanishing matrix elements between inequivalent irreducible representations;
  * `hamiltonian_block_diagonal` — the matrix of an invariant operator in a
    symmetry-adapted basis is block diagonal with respect to the symmetry label;
  * `secular_block_decoupling` (primary) — the generalized eigenvalue problem $H C = S C E$
    has a solution with eigenvalue μ iff some symmetry block has one, so the secular
    equations decouple into independent blocks;
  * `block_component_definite_symmetry` — every block component of an eigenvector is zero or
    an eigenvector of that block with the same eigenvalue (definite symmetry label);
  * `basis_change_spectrum_invariant` — an invertible change of basis leaves the generalized
    spectrum unchanged: a symmetry-adapted basis only changes the representation;
  * `selectionRuleInterfaceOf` — the kernel `SelectionRuleInterface` instantiation.

  Concrete non-triviality witnesses live in `SYMBLK.Witness`.
-/
import Proofs

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators

namespace SYMBLK

open Matrix

/-! ## The selection rule and block diagonalization -/

/-- **Selection rule.** Let a finite point group act on the orbital space through a family of
irreducible representations `ρ s` on the symmetry blocks, with pairwise inequivalent blocks.
Then an invariant operator `A` has no matrix elements between different irreducible
representations: the image of a vector supported on block `s` has zero component in every
other block `t ≠ s`. -/
theorem selection_rule_no_cross_matrix_elements {k : Type*} [Field k] {G : Type*} [Group G]
    [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]
    (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {s t : σ} (hst : t ≠ s) (x : Π s, V s) (hx : SupportedIn s x) :
    A x t = 0 :=
  crossBlock_eq_zero ρ hA hirr hineq hst x hx

/-- **Block diagonalization of the Hamiltonian.** If the symmetry blocks carry pairwise
inequivalent irreducible representations of the point group and the Hamiltonian `A` is
invariant, then its matrix in the symmetry-adapted basis is block diagonal with respect to
the irreducible-representation label. -/
theorem hamiltonian_block_diagonal {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {κ : σ → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    {A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    IsBlockDiagonal (fun q : (Σ s, κ s) => q.1) (matrixOfOperator A) :=
  matrixOfOperator_blockDiagonal ρ hA hirr hineq

/-! ## Decoupling of the generalized eigenvalue problem -/

/-- **Primary result: block decoupling of the secular problem.** Let `H` and `S` be the
Hamiltonian and overlap matrices in a symmetry-adapted basis, both block diagonal with
respect to the irreducible-representation label `b` (no matrix elements between different
irreducible representations). Then the generalized eigenvalue problem `H C = S C E` has a
solution with eigenvalue μ if and only if some symmetry block has a solution with the same
eigenvalue. The secular equations therefore separate into independent blocks of smaller
size. -/
theorem secular_block_decoupling {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (b : ι → σ) {H S : Matrix ι ι ℝ} (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S)
    (μ : ℝ) :
    (∃ c : ι → ℝ, IsGenEigenpair H S c μ) ↔
      ∃ s : σ, ∃ cs : {i // b i = s} → ℝ,
        IsGenEigenpair (blockSub b H s) (blockSub b S s) cs μ :=
  genEigen_iff_exists_block b hH hS μ

/-- **Definite symmetry labels.** Every block component of a generalized eigenvector of the
full secular problem is either zero or an eigenvector of that symmetry block with the same
eigenvalue. A computed molecular orbital therefore decomposes into components of definite
irreducible-representation label. -/
theorem block_component_definite_symmetry {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ]
    (b : ι → σ) {H S : Matrix ι ι ℝ} (hH : IsBlockDiagonal b H) (hS : IsBlockDiagonal b S)
    {c : ι → ℝ} {μ : ℝ} (h : IsGenEigenpair H S c μ) :
    ∀ s : σ, (fun j : {i // b i = s} => c j.1) = 0 ∨
      IsGenEigenpair (blockSub b H s) (blockSub b S s) (fun j => c j.1) μ :=
  genEigen_block_components b hH hS h

/-- **Basis-change invariance of the generalized spectrum.** A change of basis with
invertible matrix `T` sends the pencil `(H, S)` to `(Tᵀ H T, Tᵀ S T)`, and generalized
eigenpairs correspond by `c ↦ T c`. Hence the symmetry-adapted basis changes only the
representation of the problem: with no further truncation the complete set of eigenvalues
(and therefore energies) is unchanged. -/
theorem basis_change_spectrum_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H S T T' : Matrix ι ι ℝ} (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (c : ι → ℝ) (μ : ℝ) :
    IsGenEigenpair (Tᵀ * H * T) (Tᵀ * S * T) c μ ↔ IsGenEigenpair H S (T *ᵥ c) μ :=
  genEigen_congruence hTT' hT'T c μ

/-! ## Concrete non-triviality witnesses -/

namespace Witness

/-- The two-block Hamiltonian `diag(1, 2)` on two one-dimensional symmetry blocks. -/
def twoBlockH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

/-- The coefficient vector `(1, 0)`, supported on the first symmetry block. -/
def twoBlockVec : Fin 2 → ℝ := ![1, 0]

/-- The all-ones matrix: a matrix with a non-vanishing cross-block entry. -/
def onesH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1

/-- The two-block Hamiltonian of the witness is block diagonal. -/
theorem twoBlockH_blockDiagonal :
    IsBlockDiagonal (id : Fin 2 → Fin 2) twoBlockH := by
  intro i j hij
  simpa [twoBlockH] using Matrix.diagonal_apply_ne ![1, 2] hij

/-- The unit overlap matrix of the witness is block diagonal (orthonormal basis). -/
theorem twoBlockS_blockDiagonal :
    IsBlockDiagonal (id : Fin 2 → Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro i j hij
  have hne : i ≠ j := hij
  rw [Matrix.one_apply, if_neg hne]

/-- Explicit generalized eigenpair of the two-block witness: eigenvalue `1` with eigenvector
`(1, 0)`. This shows that the hypotheses of the primary theorem are satisfiable. -/
theorem twoBlock_genEigen :
    IsGenEigenpair twoBlockH (1 : Matrix (Fin 2) (Fin 2) ℝ) twoBlockVec 1 := by
  constructor
  · funext i
    rw [Pi.smul_apply, Matrix.one_mulVec]
    fin_cases i <;> norm_num [twoBlockH, twoBlockVec, Matrix.mulVec_diagonal]
  · intro h
    have h0 := congrFun h 0
    simp [twoBlockVec] at h0

/-- The primary theorem applies to the witness and produces a nontrivial symmetry-block
eigenpair: the block equation is actually solved by the restriction of `(1, 0)`. -/
theorem twoBlock_block_decoupling :
    ∃ s : Fin 2, ∃ cs : {i // (id : Fin 2 → Fin 2) i = s} → ℝ,
      IsGenEigenpair (blockSub (id : Fin 2 → Fin 2) twoBlockH s)
        (blockSub (id : Fin 2 → Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) s) cs 1 :=
  (genEigen_iff_exists_block (id : Fin 2 → Fin 2) twoBlockH_blockDiagonal
    twoBlockS_blockDiagonal 1).mp ⟨twoBlockVec, twoBlock_genEigen⟩

/-- The all-ones matrix has a non-vanishing cross-block matrix element, so it is **not**
block diagonal: the block-diagonality hypothesis is not vacuous. -/
theorem onesH_not_blockDiagonal :
    ¬ IsBlockDiagonal (id : Fin 2 → Fin 2) onesH := by
  intro h
  have h01 : onesH 0 1 = 0 := h 0 1 (by decide)
  simp [onesH] at h01

/-- For the non-block-diagonal all-ones matrix, the vector `(1, 1)` is a generalized
eigenvector with eigenvalue `2` whose two block components are both nonzero. Hence without
the block-diagonality hypothesis an eigenvector need not be localized in a single symmetry
block: the hypothesis is essential to the conclusion. -/
theorem onesH_genEigen_mixed :
    IsGenEigenpair onesH (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : ℝ)) 2 := by
  constructor
  · funext i
    rw [Pi.smul_apply, Matrix.one_mulVec]
    fin_cases i <;> norm_num [onesH, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  · intro h
    have h0 := congrFun h 0
    simp at h0

end Witness

end SYMBLK
