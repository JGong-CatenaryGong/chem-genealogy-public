/-
  ChemRelation — Proofs.

  Technical lemmas for the relation probe between TH-000063 (`SYMBLK`)
  and TH-000085 (`MM`).

  The left-hand accepted declarations are used verbatim (interface copies
  in `Proofs/LeftInterface.lean`):

  * `SYMBLK.hamiltonian_block_diagonal` — Schur selection rule gives a
    block-diagonal matrix of a point-group invariant operator in a
    symmetry-adapted basis;
  * `SYMBLK.secular_block_decoupling` — the generalized eigenproblem
    `H C = S C E` decouples into irreducible-representation blocks;
  * `SYMBLK.block_component_definite_symmetry` — every block component of
    an eigenvector is zero or a block eigenvector;
  * `SYMBLK.matrixOfOperator`, `IsBlockDiagonal`, `IsGenEigenpair`,
    `blockSub`, `adaptedBasisVec`.

  The right-hand injected data are `MM.Examples.ff2`, `MM.Examples.x2`,
  `MM.bondTerm`, `MM.ForceField.bondK` (interface copy in
  `Proofs/RightInterface.lean`).  No declaration is altered.
-/
import Definitions

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix
open scoped BigOperators

theorem rho_irreducible (s : Block) : Representation.IsIrreducible (rho s) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hfr : Module.finrank ℝ ((rho s).asModule) = 1 := by
    show Module.finrank ℝ (Fin 1 → ℝ) = 1
    simpa using Module.finrank_fin_fun (R := ℝ) (n := 1)
  exact (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one hfr)


/-- The three block characters are pairwise inequivalent. -/
theorem rho_inequiv {s t : Block} (hst : s ≠ t) :
    ¬ Nonempty ((rho s).Equiv (rho t)) := by
  rintro ⟨e⟩
  have hex : ∀ g : G4, chi s g = chi t g := by
    intro g
    let x : Local s → ℝ := fun _ => 1
    have hx : x ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      change (1 : ℝ) = 0 at h0
      norm_num at h0
    have hne : e x ≠ 0 := by
      intro h
      apply hx
      have h2 := e.toLinearEquiv.map_eq_zero_iff.mp h
      simpa using h2
    have h := LinearMap.congr_fun (e.isIntertwining' g) x
    simp only [LinearMap.comp_apply] at h
    rw [rho_apply, rho_apply] at h
    rw [map_smul] at h
    have h' : chi s g • (e x) = chi t g • (e x) := by simpa using h
    have hzero : (chi s g - chi t g) • (e x) = 0 := by
      rw [sub_smul, h', sub_self]
    rcases smul_eq_zero.mp hzero with hc | hv
    · linarith
    · exact absurd hv hne
  fin_cases s <;> fin_cases t
  · simp at hst
  · have := hex G4.a; norm_num [chi] at this
  · have := hex G4.b; norm_num [chi] at this
  · have := hex G4.a; norm_num [chi] at this
  · simp at hst
  · have := hex G4.a; norm_num [chi] at this
  · have := hex G4.b; norm_num [chi] at this
  · have := hex G4.a; norm_num [chi] at this
  · simp at hst




theorem bondK_invariant (k : ℝ) : SYMBLK.IsPointGroupInvariant rho (bondK k) := by
  intro g
  apply LinearMap.ext
  intro x
  funext s i
  fin_cases s <;> simp [SYMBLK.pointGroupAction, bondK, rho, chi]


/-- The bond-axis coordinate of a symmetry-adapted basis vector is one
    exactly on the trivial block. -/
lemma adaptedBasisVec_zero_zero (q : Σ s : Block, Local s) :
    SYMBLK.adaptedBasisVec q 0 0 = (if q.1 = 0 then (1 : ℝ) else 0) := by
  rcases q with ⟨s, i⟩
  by_cases hs : s = 0
  · subst hs
    fin_cases i
    simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply]
  · simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply, hs]

/-- A sigma-type element with first component `0` is the pair `⟨0, 0⟩`
    (the local block is one-dimensional). -/
lemma sigma_eq_zero_iff (q : Σ s : Block, Local s) :
    q = ⟨0, 0⟩ ↔ q.1 = 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    rcases q with ⟨s, i⟩
    simp only at h
    subst h
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl

@[simp] lemma bondMatrix_apply (k : ℝ) (p q : Σ s : Block, Local s) :
    bondMatrix k p q = SYMBLK.matrixOfOperator (bondK k) p q := rfl

lemma matrixOfOperator_bondK (k : ℝ) (p q : Σ s : Block, Local s) :
    bondMatrix k p q =
      (if p.1 = 0 then (if q.1 = 0 then k else 0) else 0) := by
  rw [bondMatrix_apply, SYMBLK.matrixOfOperator_apply]
  by_cases hp : p.1 = 0
  · rw [show (bondK k) (SYMBLK.adaptedBasisVec q) p.1 p.2
        = k * (SYMBLK.adaptedBasisVec q) 0 0 by simp [bondK, hp]]
    rw [adaptedBasisVec_zero_zero]
    by_cases hq : q.1 = 0 <;> simp [hp, hq]
  · rw [show (bondK k) (SYMBLK.adaptedBasisVec q) p.1 p.2 = 0 by simp [bondK, hp]]
    simp [hp]

lemma mulVec_bondK (k : ℝ) (c : (Σ s : Block, Local s) → ℝ)
    (p : Σ s : Block, Local s) :
    (bondMatrix k *ᵥ c) p =
      (if p.1 = 0 then k * c ⟨0, 0⟩ else 0) := by
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hp : p.1 = 0
  · rw [Finset.sum_eq_single (⟨0, 0⟩ : Σ s : Block, Local s)]
    · simp [matrixOfOperator_bondK, hp]
    · intro q _ hq
      have hq1 : q.1 ≠ 0 := fun h => hq ((sigma_eq_zero_iff q).mpr h)
      simp [matrixOfOperator_bondK, hp, hq1]
    · intro h
      exact absurd (Finset.mem_univ (⟨0, 0⟩ : Σ s : Block, Local s)) h
  · simp only [hp, ite_false]
    apply Finset.sum_eq_zero
    intro q _
    simp [matrixOfOperator_bondK, hp]


lemma single_ne_zero (q : Σ s : Block, Local s) :
    (Pi.single q (1 : ℝ) : (Σ s : Block, Local s) → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h q
  simp at h0

lemma bondMatrix_eigen_trivial (k : ℝ) :
    SYMBLK.IsGenEigenpair (bondMatrix k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ)
      (Pi.single (⟨0, 0⟩ : Σ s : Block, Local s) (1 : ℝ)) k := by
  constructor
  · rw [Matrix.one_mulVec]
    funext p
    rw [mulVec_bondK]
    by_cases hp : p.1 = 0
    · have hp' : p = ⟨0, 0⟩ := (sigma_eq_zero_iff p).mpr hp
      subst hp'
      simp [Pi.single_eq_same]
    · have hp' : p ≠ ⟨0, 0⟩ := fun h => hp ((sigma_eq_zero_iff p).mp h)
      simp [hp, Pi.single_eq_of_ne hp']
  · exact single_ne_zero ⟨0, 0⟩

lemma bondMatrix_eigen_oddY (k : ℝ) :
    SYMBLK.IsGenEigenpair (bondMatrix k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ)
      (Pi.single (⟨1, 0⟩ : Σ s : Block, Local s) (1 : ℝ)) 0 := by
  constructor
  · rw [Matrix.one_mulVec]
    funext p
    rw [mulVec_bondK]
    by_cases hp : p.1 = 0
    · have hne : (⟨0, 0⟩ : Σ s : Block, Local s) ≠ ⟨1, 0⟩ := by decide
      simp [hp]
    · simp [hp]
  · exact single_ne_zero ⟨1, 0⟩

lemma bondMatrix_eigen_oddZ (k : ℝ) :
    SYMBLK.IsGenEigenpair (bondMatrix k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ)
      (Pi.single (⟨2, 0⟩ : Σ s : Block, Local s) (1 : ℝ)) 0 := by
  constructor
  · rw [Matrix.one_mulVec]
    funext p
    rw [mulVec_bondK]
    by_cases hp : p.1 = 0
    · have hne : (⟨0, 0⟩ : Σ s : Block, Local s) ≠ ⟨2, 0⟩ := by decide
      simp [hp]
    · simp [hp]
  · exact single_ne_zero ⟨2, 0⟩

lemma bondMatrix_blockDiagonal (k : ℝ) :
    SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1) (bondMatrix k) :=
  SYMBLK.hamiltonian_block_diagonal rho (bondK_invariant k) rho_irreducible
    (fun s t h => rho_inequiv (s := s) (t := t) h)

lemma identity_blockDiagonal :
    SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) := by
  intro i j hij
  rw [Matrix.one_apply]
  by_cases h : i = j
  · exact absurd (congrArg (fun q : Σ s : Block, Local s => q.1) h) hij
  · simp [h]


/-- **Block decoupling of the bond force-constant secular problem.** The
    left-hand theorem `SYMBLK.secular_block_decoupling` applied to the
    symmetry-adapted bond matrix: a generalized eigenpair of the full
    problem exists iff some irreducible-representation block has one. -/
theorem bondMatrix_decoupling (k μ : ℝ) :
    (∃ c : (Σ s : Block, Local s) → ℝ,
        SYMBLK.IsGenEigenpair (bondMatrix k)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c μ) ↔
      ∃ s : Block, ∃ cs : {i // (fun q : Σ s : Block, Local s => q.1) i = s} → ℝ,
        SYMBLK.IsGenEigenpair
          (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix k) s)
          (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
            (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s) cs μ :=
  SYMBLK.secular_block_decoupling (fun q : Σ s : Block, Local s => q.1)
    (bondMatrix_blockDiagonal k) identity_blockDiagonal μ

/-- The bond-stretch eigenvalue `k` is realized in a symmetry block. -/
theorem exists_block_eigen_trivial (k : ℝ) :
    ∃ s : Block, ∃ cs : {i // (fun q : Σ s : Block, Local s => q.1) i = s} → ℝ,
      SYMBLK.IsGenEigenpair
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix k) s)
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s) cs k :=
  (bondMatrix_decoupling k k).mp
    ⟨Pi.single (⟨0, 0⟩ : Σ s : Block, Local s) (1 : ℝ), bondMatrix_eigen_trivial k⟩

/-- The transverse zero eigenvalue is realized in a symmetry block. -/
theorem exists_block_eigen_odd (k : ℝ) :
    ∃ s : Block, ∃ cs : {i // (fun q : Σ s : Block, Local s => q.1) i = s} → ℝ,
      SYMBLK.IsGenEigenpair
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix k) s)
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s) cs 0 :=
  (bondMatrix_decoupling k 0).mp
    ⟨Pi.single (⟨1, 0⟩ : Σ s : Block, Local s) (1 : ℝ), bondMatrix_eigen_oddY k⟩

/-- **Definite symmetry labels for bond-force-constant eigenvectors.** Every
    block component of a full generalized eigenvector is either zero or a
    generalized eigenvector of that symmetry block with the same eigenvalue. -/
theorem bondMatrix_definite_symmetry (k : ℝ) {c : (Σ s : Block, Local s) → ℝ} {μ : ℝ}
    (h : SYMBLK.IsGenEigenpair (bondMatrix k)
      (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) c μ) :
    ∀ s : Block, (fun j : {i // (fun q : Σ s : Block, Local s => q.1) i = s} => c j.1) = 0 ∨
      SYMBLK.IsGenEigenpair
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1) (bondMatrix k) s)
        (SYMBLK.blockSub (fun q : Σ s : Block, Local s => q.1)
          (1 : Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ) s)
        (fun j => c j.1) μ :=
  SYMBLK.block_component_definite_symmetry (fun q : Σ s : Block, Local s => q.1)
    (bondMatrix_blockDiagonal k) identity_blockDiagonal h


/-- A linear operator with a cross-block matrix element: it maps the
    bond-axis coordinate of block `0` into block `1` and kills the other
    components.  It is the boundary witness showing that point-group
    invariance is essential for block diagonalization. -/
@[simp] lemma crossMatrix_apply (p q : Σ s : Block, Local s) :
    crossMatrix p q = SYMBLK.matrixOfOperator crossOp p q := rfl

lemma matrixOfOperator_cross (p q : Σ s : Block, Local s) :
    crossMatrix p q =
      (if p.1 = 1 then (if q.1 = 0 then 1 else 0) else 0) := by
  rw [crossMatrix_apply, SYMBLK.matrixOfOperator_apply]
  by_cases hp : p.1 = 1
  · rw [show crossOp (SYMBLK.adaptedBasisVec q) p.1 p.2
        = (SYMBLK.adaptedBasisVec q) 0 0 by simp [crossOp, hp]]
    rw [adaptedBasisVec_zero_zero]
    by_cases hq : q.1 = 0 <;> simp [hp, hq]
  · rw [show crossOp (SYMBLK.adaptedBasisVec q) p.1 p.2 = 0 by simp [crossOp, hp]]
    simp [hp]

/-- The cross-block operator is not point-group invariant. -/
theorem cross_not_invariant : ¬ SYMBLK.IsPointGroupInvariant rho crossOp := by
  intro h
  have hx := LinearMap.congr_fun (h G4.a)
    (SYMBLK.adaptedBasisVec (⟨0, 0⟩ : Σ s : Block, Local s))
  have h1 := congrFun (congrFun hx (1 : Block)) (0 : Local 1)
  simp [SYMBLK.pointGroupAction, crossOp, rho, chi, SYMBLK.adaptedBasisVec,
    LinearMap.single_apply] at h1
  norm_num at h1

/-- The cross-block operator is not block diagonal: its `(1,0)` matrix
    element couples two different irreducible representations. -/
theorem cross_not_blockDiagonal :
    ¬ SYMBLK.IsBlockDiagonal (fun q : Σ s : Block, Local s => q.1) crossMatrix := by
  intro h
  have hne : (fun q : Σ s : Block, Local s => q.1) (⟨1, 0⟩ : Σ s : Block, Local s) ≠
      (fun q : Σ s : Block, Local s => q.1) (⟨0, 0⟩ : Σ s : Block, Local s) := by decide
  have h01 := h ⟨1, 0⟩ ⟨0, 0⟩ hne
  rw [matrixOfOperator_cross] at h01
  norm_num at h01


end ChemRelation
