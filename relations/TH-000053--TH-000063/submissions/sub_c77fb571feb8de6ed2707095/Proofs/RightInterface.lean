/-
  Source-annotated interface copy — Theory TH-000063 v3
  (Symmetry-Adapted Basis Block Diagonalization / 对称性匹配基的分块对角化);
  namespace `SYMBLK`.
  theory_no: TH-000063
  version: 3
  submission_id: sub_10bb7d397e2cc6b4526fc642
  repo_path: theories/TH-000063/v3/submissions/sub_10bb7d397e2cc6b4526fc642
  repo_commit: a1d4d1998680c2a93e1b3d1ab4f27029ba2173df

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Group.lean`, `Proofs/Matrix.lean`, `Proofs/Bridge.lean`, `Statements.lean` (declaration names,
  signatures, definition bodies and proof texts preserved).  Only the
  module-level `import` lines were lifted to the top of this file and the
  artifact-local imports `import Definitions`, `import Proofs.Group`, `import Proofs`
  were dropped because the source modules form one interface module here.  Each source module's body is
  wrapped in its own `section`, so file-scoped `variable` declarations
  expire exactly where they did in the original module.  No declaration
  is altered.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Intertwining

section RightInterfacePart0
/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Definitions module.

  Theory Card (statement_en). Let $\\hat H$ be invariant under every operation of a finite
  point group, and let symmetry-adapted functions $\\chi_{\\mu}^{\\Gamma}$ transform as
  irreducible representation Γ. For $\\Gamma \\ne \\Gamma'$,
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\hat H | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$ and
  $\\langle \\chi_{\\mu}^{\\Gamma} | \\chi_{\\nu}^{\\Gamma'} \\rangle = 0$. Consequently the
  generalized eigenvalue problem $H C = S C E$ has no matrix elements between different
  irreducible representations and can be solved separately within each block. A
  symmetry-adapted basis changes only the representation of the problem: with no further
  truncation, the complete set of eigenvalues and energies is unchanged.

  This file introduces:
  * a point-group action on a direct sum of symmetry blocks, given blockwise by irreducible
    representations `ρ s` (`pointGroupAction`), and the induced notion of an invariant
    operator (`IsPointGroupInvariant`);
  * the block component `blockComponent A s t` of an operator, i.e. the operator matrix
    element map from block `s` to block `t`;
  * the support predicate `SupportedIn s`;
  * the symmetry label of a symmetry-adapted basis function (`symmetryLabel`), the
    block-diagonality predicate `IsBlockDiagonal`, the block submatrix `blockSub`, and the
    generalized eigenpair predicate `IsGenEigenpair` for the pencil `(H, S)`;
  * the symmetry-adapted basis vector `adaptedBasisVec` and the matrix `matrixOfOperator`
    of an operator in that basis.

  The kernel interface `ChemLean.Kernel.Symmetry` (structures `SymmetryAction`,
  `SelectionRuleInterface`, definition `IsInvariantObservable`) is imported and instantiated
  in `Proofs/Group.lean` / `Statements.lean`.
-/
set_option linter.unusedSectionVars false

namespace SYMBLK

open Matrix

/-! ## 1. Point-group action on a direct sum of symmetry blocks -/

section PointGroup

variable {k : Type*} [Field k]
variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]

/-- The action of a point-group operation `g` on the symmetry-decomposed orbital space
`Π s, V s`, acting blockwise through the irreducible representation `ρ s`. -/
noncomputable def pointGroupAction (ρ : ∀ s, Representation k G (V s)) (g : G) :
    (Π s, V s) →ₗ[k] (Π s, V s) where
  toFun x s := ρ s g (x s)
  map_add' x y := by
    ext s
    simp
  map_smul' a x := by
    ext s
    simp

@[simp] lemma pointGroupAction_apply (ρ : ∀ s, Representation k G (V s)) (g : G)
    (x : Π s, V s) :
    pointGroupAction ρ g x = fun s => ρ s g (x s) := rfl

/-- A point-group operation maps a vector supported on block `s` to a vector supported on the
same block, the block vector being transformed by the irreducible representation `ρ s`. -/
lemma pointGroupAction_single (ρ : ∀ s, Representation k G (V s)) (g : G) (s : σ)
    (v : V s) :
    pointGroupAction ρ g (LinearMap.single k V s v)
      = LinearMap.single k V s (ρ s g v) := by
  funext t
  by_cases h : t = s
  · subst h
    simp [pointGroupAction_apply]
  · simp [pointGroupAction_apply, Pi.single_eq_of_ne h]

/-- **Invariance of the Hamiltonian under the point group.** A linear operator `A` on the
orbital space is invariant when it commutes with every point-group operation. -/
def IsPointGroupInvariant (ρ : ∀ s, Representation k G (V s))
    (A : (Π s, V s) →ₗ[k] (Π s, V s)) : Prop :=
  ∀ g : G, A.comp (pointGroupAction ρ g) = (pointGroupAction ρ g).comp A

/-- The `(s,t)` block component of `A`: the `t`-component of `A` applied to a vector supported
on block `s`, as a linear map `V s →ₗ V t`. This map sends symmetry block `s` into symmetry
block `t` and is the operator-level matrix element between the two blocks. -/
noncomputable def blockComponent (A : (Π s, V s) →ₗ[k] (Π s, V s)) (s t : σ) :
    V s →ₗ[k] V t :=
  (LinearMap.proj t).comp (A.comp (LinearMap.single k V s))

lemma blockComponent_apply (A : (Π s, V s) →ₗ[k] (Π s, V s)) (s t : σ) (v : V s) :
    blockComponent A s t v = A (LinearMap.single k V s v) t := rfl

/-- A vector of the symmetry-decomposed orbital space is supported on the symmetry block `s`
when all its other components vanish. -/
def SupportedIn (s : σ) (x : Π s, V s) : Prop :=
  ∀ u : σ, u ≠ s → x u = 0

end PointGroup

/-! ## 2. Symmetry labels, block-diagonal matrices and the generalized eigenproblem -/

section Matrices

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The symmetry label (irreducible-representation label) of a symmetry-adapted basis function
`q : Σ s, κ s`. -/
def symmetryLabel {κ : σ → Type*} (q : (Σ s, κ s)) : σ :=
  q.1

/-- A matrix is **block diagonal** with respect to the symmetry-label map `b` when every entry
that couples two different irreducible representations vanishes. -/
def IsBlockDiagonal (b : ι → σ) (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, b i ≠ b j → M i j = 0

/-- The diagonal block of `M` belonging to the irreducible representation `s`, i.e. the
symmetry-reduced matrix of the secular problem restricted to that block. -/
def blockSub (b : ι → σ) (M : Matrix ι ι ℝ) (s : σ) :
    Matrix {i // b i = s} {i // b i = s} ℝ :=
  fun i j => M i.1 j.1

/-- A **generalized eigenpair** of the matrix pencil `(H, S)` is a nonzero coefficient vector
`c` with `H c = λ S c` (the finite-basis secular problem `H C = S C E`). -/
def IsGenEigenpair (H S : Matrix ι ι ℝ) (c : ι → ℝ) (μ : ℝ) : Prop :=
  H *ᵥ c = μ • (S *ᵥ c) ∧ c ≠ 0

end Matrices

/-! ## 3. Symmetry-adapted basis and the matrix of an operator -/

section AdaptedBasis

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]

/-- The symmetry-adapted basis vector labelled by `q : Σ s, κ s`: the local basis function
`q.2` inside symmetry block `q.1` and zero in all other blocks. -/
noncomputable def adaptedBasisVec (q : (Σ s, κ s)) : (Π s, κ s → ℝ) :=
  LinearMap.single ℝ (fun s => κ s → ℝ) q.1 (Pi.single q.2 1)

/-- The matrix of a linear operator `A` in the symmetry-adapted basis indexed by
`Σ s, κ s`, where block `s` carries the local basis `κ s`. Its entry `(p, q)` is the `p`
coordinate of the image of the `q`-th symmetry-adapted basis function. -/
noncomputable def matrixOfOperator
    (A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)) (p q : (Σ s, κ s)) : ℝ :=
  blockComponent A q.1 p.1 (Pi.single q.2 1) p.2

/-- The symmetry-adapted basis vector is the blockwise single-vector construction. -/
lemma adaptedBasisVec_eq_single (q : (Σ s, κ s)) :
    adaptedBasisVec q
      = LinearMap.single ℝ (fun s => κ s → ℝ) q.1 (Pi.single q.2 1) := rfl

/-- The matrix element `(p,q)` of `A` in the symmetry-adapted basis is the `p`-coordinate of
the image of the `q`-th symmetry-adapted basis vector. -/
lemma matrixOfOperator_apply
    (A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)) (p q : (Σ s, κ s)) :
    matrixOfOperator A p q = A (adaptedBasisVec q) p.1 p.2 := rfl

end AdaptedBasis

end SYMBLK

end RightInterfacePart0

section RightInterfacePart1
/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proofs module: the group-theoretic selection rule.

  Main content: if the symmetry blocks carry pairwise inequivalent irreducible
  representations of a finite point group and an operator `A` is invariant under every
  point-group operation, then the `(s,t)` block component of `A` with `s ≠ t` vanishes
  (Schur's lemma), hence `A` has no matrix elements between different irreducible
  representations.

  The argument uses the Mathlib representation-theory API
  (`Representation.IntertwiningMap`, `Representation.IsIrreducible`) and the field-generic
  form of Schur's lemma `Representation.IsIrreducible.bijective_or_eq_zero` together with
  the instance `Subsingleton (IntertwiningMap ρ σ)` for inequivalent irreducible `ρ, σ`.
-/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace SYMBLK

open Matrix

section PointGroup

variable {k : Type*} [Field k]
variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]

/-- The `(s,t)` block of an invariant operator intertwines the two irreducible
representations: it commutes with the point-group action. -/
theorem blockComponent_intertwines (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A) (s t : σ) :
    ∀ g : G, (blockComponent A s t).comp (ρ s g) = (ρ t g).comp (blockComponent A s t) := by
  intro g
  ext v
  have h := LinearMap.congr_fun (hA g) (LinearMap.single k V s v)
  simp only [LinearMap.comp_apply] at h
  rw [pointGroupAction_single] at h
  show A (LinearMap.single k V s ((ρ s g) v)) t = (ρ t g) (A (LinearMap.single k V s v) t)
  rw [h]
  rfl

/-- **Schur's lemma for symmetry-adapted blocks.** If two blocks carry inequivalent
irreducible representations, every intertwining map between them is zero; in particular the
`(s,t)` block component of a point-group invariant operator vanishes. -/
theorem blockComponent_eq_zero (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A) (s t : σ)
    [Representation.IsIrreducible (ρ s)] [Representation.IsIrreducible (ρ t)]
    (hineq : ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    blockComponent A s t = 0 := by
  haveI : IsEmpty ((ρ s).Equiv (ρ t)) := not_nonempty_iff.mp hineq
  haveI : Subsingleton (Representation.IntertwiningMap (ρ s) (ρ t)) := inferInstance
  have hf : (Representation.IntertwiningMap.mk (blockComponent A s t)
      (blockComponent_intertwines ρ hA s t) :
      Representation.IntertwiningMap (ρ s) (ρ t)) = 0 := Subsingleton.elim _ _
  have hfun : (blockComponent A s t : V s → V t) = 0 := by
    have hcoe := congrArg
      (fun f : Representation.IntertwiningMap (ρ s) (ρ t) => (f : V s → V t)) hf
    simpa using hcoe
  exact LinearMap.ext fun v => by simpa using congrFun hfun v

/-- **Selection rule (operator form).** An invariant operator has no matrix elements between
inequivalent irreducible representations: the image of any vector supported on block `s` has
zero component in every other block `t ≠ s`. -/
theorem crossBlock_eq_zero (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {s t : σ} (hst : t ≠ s) (x : Π s, V s) (hx : SupportedIn s x) :
    A x t = 0 := by
  haveI := hirr s
  haveI := hirr t
  haveI : IsEmpty ((ρ s).Equiv (ρ t)) := not_nonempty_iff.mp (hineq s t hst.symm)
  have hzero := blockComponent_eq_zero ρ hA s t (hineq s t hst.symm)
  have hx' : x = LinearMap.single k V s (x s) := by
    funext u
    by_cases h : u = s
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h, hx u h]
  rw [hx']
  have hcomp : blockComponent A s t (x s) = 0 := by
    rw [hzero]
    rfl
  simpa [blockComponent_apply] using hcomp

/-- **Block preservation.** An invariant operator maps every symmetry block into itself:
the component of `A x` in a different block vanishes whenever `x` is supported on block `s`.
This is the operator-level statement that the Hamiltonian is block diagonal in a
symmetry-adapted basis. -/
theorem equivariant_preserves_block (ρ : ∀ s, Representation k G (V s))
    {A : (Π s, V s) →ₗ[k] (Π s, V s)} (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {s : σ} (x : Π s, V s) (hx : SupportedIn s x) :
    ∀ t : σ, t ≠ s → A x t = 0 :=
  fun t hst => crossBlock_eq_zero ρ hA hirr hineq hst x hx

end PointGroup

end SYMBLK

end RightInterfacePart1

section RightInterfacePart2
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

end RightInterfacePart2

section RightInterfacePart3
/-
  Theory TH-000063 — Symmetry-Adapted Basis Block Diagonalization
  (对称性匹配基的分块对角化)

  Proofs module: bridge from the group-theoretic selection rule to matrix structure.

  * `matrixOfOperator_blockDiagonal` — if the symmetry blocks `κ s` carry pairwise
    inequivalent irreducible representations of the point group and the operator `A` is
    invariant, then the matrix of `A` in the symmetry-adapted basis is block diagonal: it has
    no matrix elements between different irreducible representations.
  * `pointGroupMulAction`, `pointGroupSymmetryAction` — the point-group action packaged
    through the shared kernel interface `ChemLean.Kernel.SymmetryAction`.
  * `selectionRuleInterfaceOf` — the selection rule as an instance of the shared kernel
    interface `ChemLean.Kernel.SelectionRuleInterface`.
-/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace SYMBLK

open Matrix

/-! ## The matrix of an invariant operator is block diagonal -/

section MatrixBridge

variable {G : Type*} [Group G]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]

/-- **Block diagonalization of an invariant operator.** If the symmetry blocks carry
pairwise inequivalent irreducible representations and `A` is invariant under the point group,
then the matrix of `A` in the symmetry-adapted basis has no entries between different
irreducible representations: it is block diagonal with respect to the symmetry label. -/
theorem matrixOfOperator_blockDiagonal
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    {A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)}
    (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    IsBlockDiagonal (fun q : (Σ s, κ s) => q.1) (matrixOfOperator A) := by
  intro p q hpq
  have hne : q.1 ≠ p.1 := fun h => hpq h.symm
  haveI := hirr q.1
  haveI := hirr p.1
  have hzero : blockComponent A q.1 p.1 = 0 :=
    blockComponent_eq_zero ρ hA q.1 p.1 (hineq q.1 p.1 hne)
  show matrixOfOperator A p q = 0
  simp only [matrixOfOperator]
  rw [hzero]
  rfl

/-! ## Kernel interfaces -/

/-- The point-group action on the symmetry-decomposed orbital space, packaged as the
`MulAction` used by the kernel's `SymmetryAction` interface. -/
noncomputable def pointGroupMulAction (ρ : ∀ s, Representation ℝ G (κ s → ℝ)) :
    MulAction G (Π s, κ s → ℝ) where
  smul g x := pointGroupAction ρ g x
  one_smul x := by
    funext s
    show ρ s 1 (x s) = x s
    rw [map_one]
    rfl
  mul_smul g h x := by
    funext s
    show ρ s (g * h) (x s) = ρ s g (ρ s h (x s))
    rw [map_mul]
    rfl

/-- The point-group action packaged through the shared kernel interface
`ChemLean.Kernel.SymmetryAction`. The `MulAction` instance is passed explicitly; it is
normally instantiated with `pointGroupMulAction ρ`. -/
noncomputable def pointGroupSymmetryAction (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (inst : MulAction G (Π s, κ s → ℝ)) :
    @ChemLean.Kernel.SymmetryAction G (Π s, κ s → ℝ) _ inst :=
  ⟨"finite point group acting on symmetry-adapted orbital blocks"⟩

/-- **Selection rule as a kernel interface.** The symmetry selection rule is an instance of
the shared kernel structure `ChemLean.Kernel.SelectionRuleInterface`: matrix elements of an
invariant operator between states of different symmetry label are forbidden and vanish. -/
noncomputable def selectionRuleInterfaceOf
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    {A : (Π s, κ s → ℝ) →ₗ[ℝ] (Π s, κ s → ℝ)}
    (hA : IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))) :
    ChemLean.Kernel.SelectionRuleInterface (Σ s, κ s) where
  matrixElement := matrixOfOperator A
  forbidden p q := p.1 ≠ q.1
  vanishes_of_forbidden p q h := matrixOfOperator_blockDiagonal ρ hA hirr hineq p q h

end MatrixBridge

end SYMBLK

end RightInterfacePart3

section RightInterfacePart4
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

end RightInterfacePart4
