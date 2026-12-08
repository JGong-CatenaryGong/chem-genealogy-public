/-
  ChemRelation — Statements.

  Main relation declaration `ChemRelation.Result`, its nonempty concrete witness
  `ChemRelation.witness`, and the compatibility-boundary facts.

  Relation kind: `conditionalComposition` (symmetry-adapted SCF).

  Reading. The left endpoint TH-000053 builds, from occupied spin-orbitals, the
  Fock operator `f̂ = ĥ + ∑_{j∈occ} (Ĵ_j − K̂_j)` (`HFSCF.HFModel.fock`) whose
  eigen-orbitals are the occupied spin-orbitals (`HFSCF.HFModel.IsFockSolution`).
  The right endpoint TH-000063 proves that a point-group invariant operator has
  vanishing matrix elements between inequivalent irreducible representations, so
  that the generalized secular problem `HC = SCE` decouples into symmetry blocks.

  Hypotheses of `ChemRelation.Result`:

  * left endpoint premises: `Bv : HFSCF.VariationalFockBridge M` and
    `hopt : HFSCF.HFModel.IsHFOptimal M` (variational optimality implies the
    Fock equations);
  * cross-theory bridge: `B : ChemRelation.SCFSymmetryBridge M ρ` (invariance of the
    one-electron part, equivariance of the Coulomb-minus-exchange contribution) and
    `hsc : ChemRelation.SymmetryComplete M ρ M.orbital` (the occupied set is
    symmetry-complete);
  * right endpoint premises: `hirr`/`hineq` (irreducible, pairwise inequivalent
    block representations) and `hS : SYMBLK.IsBlockDiagonal (irrepLabel κ) S`
    (block-diagonal overlap matrix).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix

section Main
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
variable {ι : Type*}

/-- **The bundled conclusion of the relation.** Under the hypotheses of
`ChemRelation.Result`, the left endpoint's Fock equations compose with the right
endpoint's symmetry-adapted block diagonalization:

* left endpoint alone: `fockSolution`, `selfConsistent`;
* bridge: `fockInvariant` — the Fock operator is point-group invariant;
* right endpoint applied to the Fock operator: `crossBlockZero` (selection rule),
  `fockMatrixBlockDiagonal`, `secularDecoupling`, `definiteSymmetry`,
  `spectrumBasisChange`;
* composition products: `occupiedBlockEigen` (every occupied orbital decomposes
  into block-supported Fock eigen-orbitals), `roothaanHall` and
  `occupiedBlockRoothaanHall` (the Fock equations in matrix form are Roothaan–Hall
  eigenpairs of the Fock matrix and of its symmetry blocks), `scfSymmetrize`
  (every SCF step from a symmetry-complete orbital set admits a symmetry-adapted
  output);
* premise bookkeeping: `completenessIff` — Fock invariance holds if and only if
  the occupied set is symmetry-complete. -/
structure RelationResult (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (S : Matrix (Label κ) (Label κ) ℝ) : Prop where
  /-- Left endpoint: the occupied spin-orbitals satisfy the Fock equations. -/
  fockSolution : HFSCF.HFModel.IsFockSolution M
  /-- Left endpoint: the model is self-consistent on its own orbitals. -/
  selfConsistent : HFSCF.HFModel.IsSelfConsistent M (HFSCF.HFModel.orbital M)
  /-- Bridge: the self-consistent Fock operator is point-group invariant. -/
  fockInvariant : SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M))
  /-- Right endpoint's selection rule applied to the Fock operator: no cross-block
  matrix elements. -/
  crossBlockZero : ∀ {s t : σ}, t ≠ s → ∀ x : SpinOrb κ, SYMBLK.SupportedIn s x →
    HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M) x t = 0
  /-- Every occupied Fock eigen-orbital decomposes into block components that are
  again Fock eigen-orbitals with the same orbital energy. -/
  occupiedBlockEigen : ∀ i ∈ HFSCF.HFModel.occ M, ∀ s : σ,
    HFSCF.HFModel.orbital M i s = 0 ∨
      ∃ ε : ℝ, HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M)
        (LinearMap.single ℝ (fun s => κ s → ℝ) s (HFSCF.HFModel.orbital M i s))
        = ε • LinearMap.single ℝ (fun s => κ s → ℝ) s (HFSCF.HFModel.orbital M i s)
  /-- Matrix form of the Fock equations: each occupied orbital is a Roothaan–Hall
  eigenpair of the Fock matrix with its orbital energy. -/
  roothaanHall : ∀ i ∈ HFSCF.HFModel.occ M, ∃ ε : ℝ,
    SYMBLK.IsGenEigenpair (fockMatrix M) 1 (coeffs (HFSCF.HFModel.orbital M i)) ε
  /-- Matrix form, block level: the block components of each occupied orbital's
  coefficient vector are zero or Roothaan–Hall eigenpairs of that block with the
  same orbital energy. -/
  occupiedBlockRoothaanHall : ∀ i ∈ HFSCF.HFModel.occ M, ∀ s : σ,
    (fun j : {q // irrepLabel κ q = s} => coeffs (HFSCF.HFModel.orbital M i) j.1) = 0 ∨
      ∃ ε : ℝ, SYMBLK.IsGenEigenpair (SYMBLK.blockSub (irrepLabel κ) (fockMatrix M) s)
        (SYMBLK.blockSub (irrepLabel κ) 1 s)
        (fun j : {q // irrepLabel κ q = s} => coeffs (HFSCF.HFModel.orbital M i) j.1) ε
  /-- The Fock matrix is block diagonal in the symmetry-adapted basis. -/
  fockMatrixBlockDiagonal : SYMBLK.IsBlockDiagonal (irrepLabel κ) (fockMatrix M)
  /-- The Roothaan–Hall secular problem decouples into symmetry blocks. -/
  secularDecoupling : ∀ μ : ℝ,
    (∃ c : Label κ → ℝ, SYMBLK.IsGenEigenpair (fockMatrix M) S c μ) ↔
      ∃ s : σ, ∃ cs : {i // irrepLabel κ i = s} → ℝ,
        SYMBLK.IsGenEigenpair (SYMBLK.blockSub (irrepLabel κ) (fockMatrix M) s)
          (SYMBLK.blockSub (irrepLabel κ) S s) cs μ
  /-- Every eigenvector of the Roothaan–Hall problem has definite symmetry labels. -/
  definiteSymmetry : ∀ {c : Label κ → ℝ} {μ : ℝ}, SYMBLK.IsGenEigenpair (fockMatrix M) S c μ →
    ∀ s : σ, (fun j : {i // irrepLabel κ i = s} => c j.1) = 0 ∨
      SYMBLK.IsGenEigenpair (SYMBLK.blockSub (irrepLabel κ) (fockMatrix M) s)
        (SYMBLK.blockSub (irrepLabel κ) S s) (fun j => c j.1) μ
  /-- A symmetry-adapted basis change preserves the orbital energies: the
  generalized spectrum of the Roothaan–Hall pencil is invariant. -/
  spectrumBasisChange : ∀ T T' : Matrix (Label κ) (Label κ) ℝ, T * T' = 1 → T' * T = 1 →
    ∀ (c : Label κ → ℝ) (μ : ℝ),
      SYMBLK.IsGenEigenpair (Tᵀ * fockMatrix M * T) (Tᵀ * S * T) c μ ↔
        SYMBLK.IsGenEigenpair (fockMatrix M) S (T *ᵥ c) μ
  /-- Every SCF step whose input orbitals are symmetry-complete admits a
  symmetry-adapted output (block-supported new orbitals). -/
  scfSymmetrize : ∀ orb orb' : ι → SpinOrb κ, HFSCF.HFModel.SCFStep M orb orb' →
    SymmetryComplete M ρ orb →
    ∃ orb'' : ι → SpinOrb κ, HFSCF.HFModel.SCFStep M orb orb'' ∧
      ∀ i ∈ HFSCF.HFModel.occ M, ∃ s : σ, SYMBLK.SupportedIn s (orb'' i)
  /-- Premise bookkeeping: the Fock operator built from any orbital assignment is
  point-group invariant if and only if that assignment is symmetry-complete. -/
  completenessIff : ∀ orb : ι → SpinOrb κ,
    SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M orb) ↔ SymmetryComplete M ρ orb

variable (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))

/-- **Main declaration `ChemRelation.Result`.** For a Hartree–Fock model `M` on a
direct sum of symmetry blocks carrying irreducible, pairwise inequivalent
representations `ρ` of a finite point group, given

* the left endpoint's bridge premise `Bv` and variational optimality `hopt`,
* the operator-level bridge premises `B` and the symmetry-completeness `hsc` of the
  occupied set,
* the right endpoint's premises: irreducible (`hirr`) and pairwise inequivalent
  (`hineq`) block representations, and a block-diagonal overlap matrix `S` (`hS`),

the left endpoint's Fock equations and the right endpoint's block diagonalization
compose: the Fock operator is point-group invariant, has no cross-block matrix
elements, its symmetry-adapted matrix is block diagonal, the Roothaan–Hall problem
decouples into symmetry blocks with definite symmetry labels and a basis-change
invariant spectrum, occupied orbitals decompose into block-supported eigen-orbitals,
and SCF steps from symmetry-complete orbitals have symmetry-adapted outputs. -/
theorem Result (B : SCFSymmetryBridge M ρ) (Bv : HFSCF.VariationalFockBridge M)
    (hopt : HFSCF.HFModel.IsHFOptimal M) (hsc : SymmetryComplete M ρ (HFSCF.HFModel.orbital M))
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    (S : Matrix (Label κ) (Label κ) ℝ) (hS : SYMBLK.IsBlockDiagonal (irrepLabel κ) S) :
    RelationResult M ρ S := by
  have hsol : HFSCF.HFModel.IsFockSolution M :=
    HFSCF.HFModel.fock_equations_of_bridge M Bv hopt
  have hinv : SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M)) :=
    (fock_invariant_iff M ρ B _).mpr hsc
  have hbd : SYMBLK.IsBlockDiagonal (irrepLabel κ) (fockMatrix M) :=
    SYMBLK.hamiltonian_block_diagonal ρ hinv hirr hineq
  refine ⟨hsol, HFSCF.HFModel.isFockSolution_iff_selfConsistent M |>.mp hsol, hinv,
    fun ht x hx => SYMBLK.selection_rule_no_cross_matrix_elements ρ hinv hirr hineq ht x hx,
    ?_, ?_, ?_, hbd, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi s
    obtain ⟨hne, ε, hε⟩ := hsol i hi
    by_cases hs : HFSCF.HFModel.orbital M i s = 0
    · exact Or.inl hs
    · exact Or.inr ⟨ε, blockComponent_eigen ρ hinv hirr hineq hε s⟩
  · intro i hi
    obtain ⟨hne, ε, hε⟩ := hsol i hi
    exact ⟨ε, roothaanHall_of_fock M hne hε⟩
  · intro i hi s
    obtain ⟨hne, ε, hε⟩ := hsol i hi
    rcases SYMBLK.block_component_definite_symmetry (irrepLabel κ) hbd one_blockDiagonal
      (roothaanHall_of_fock M hne hε) s with h | h
    · exact Or.inl h
    · exact Or.inr ⟨ε, h⟩
  · intro μ
    exact SYMBLK.secular_block_decoupling (irrepLabel κ) hbd hS μ
  · intro c μ h s
    exact SYMBLK.block_component_definite_symmetry (irrepLabel κ) hbd hS h s
  · intro T T' hTT' hT'T c μ
    exact SYMBLK.basis_change_spectrum_invariant hTT' hT'T c μ
  · intro orb orb' hstep hsc'
    exact scf_step_symmetrize M ρ hirr hineq ((fock_invariant_iff M ρ B orb).mpr hsc') hstep
  · exact fun orb => fock_invariant_iff M ρ B orb

end Main

/-! ## The concrete witness -/

/-- **Nonempty concrete witness.** The two-block toy model `witnessModel` (point
group `G2` = {e, r}, blocks `Blk = Fin 2`, each one-dimensional, occupied orbitals
`e 0` (trivial block) and `e 1` (sign block), overlap matrix `S = 1`) satisfies all
hypotheses of `ChemRelation.Result`: the bridge premises `witnessBridge`, the left
endpoint's premise `witnessVariationalBridge` with `witnessModel_isHFOptimal`, the
symmetry-completeness `witnessModel_symmetryComplete`, irreducibility and
inequivalence of the two block representations, and the block-diagonal unit
overlap matrix. -/
theorem witness : RelationResult witnessModel rho (1 : Matrix (Label Loc) (Label Loc) ℝ) :=
  Result witnessModel rho witnessBridge witnessVariationalBridge witnessModel_isHFOptimal
    witnessModel_symmetryComplete rho_irreducible (fun s t h => rho_inequiv (s := s) (t := t) h)
    1 one_blockDiagonal

/-- A variational record for the witness (left endpoint's `HFSCF.HFRayleigh`):
the placeholder determinant energy, every state admissible, exact energy `0`. -/
def witnessRayleigh : HFSCF.HFRayleigh (Blk → Orb) where
  energy := wDetEnergy
  admissible := fun _ => True
  Eexact := 0
  exact_le := fun s _ => add_nonneg (sq_nonneg (s 0 1 0)) (sq_nonneg (s 1 0 0))
  IsDeterminant := fun _ => True
  det_admissible := fun _ _ => trivial
  hf := HFSCF.HFModel.orbital witnessModel
  hf_isDet := trivial
  hf_optimal := fun s _ => witnessModel_isHFOptimal s

/-- The left endpoint's main theorem `HFSCF.hf_scf_main` holds on the witness: its
variational premises and the symmetry bridge are simultaneously satisfiable. -/
theorem witness_left_main :
    HFSCF.HFSelfConsistentFieldStatement witnessModel witnessRayleigh
      (fun _ : ℕ => HFSCF.HFModel.orbital witnessModel) :=
  HFSCF.hf_scf_main witnessModel witnessRayleigh witnessVariationalBridge witnessModel_isHFOptimal _
    (fun _ => (HFSCF.HFModel.isFockSolution_iff_selfConsistent witnessModel).mp
      witnessModel_isFockSolution)

/-- **Full witness**: the complete statement of the left endpoint (Fock equations,
self-consistency, energy upper bound, correlation energy) and the symmetry
conclusions of the relation hold together on the concrete model. -/
theorem witness_full :
    HFSCF.HFSelfConsistentFieldStatement witnessModel witnessRayleigh
        (fun _ : ℕ => HFSCF.HFModel.orbital witnessModel) ∧
      RelationResult witnessModel rho (1 : Matrix (Label Loc) (Label Loc) ℝ) :=
  ⟨witness_left_main, witness⟩

/-- In the witness the Fock equations hold nontrivially: the two occupied orbitals
have the distinct orbital energies `2` and `3`, one in each symmetry block. -/
theorem witness_orbitalEnergies :
    (HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 0) = (2 : ℝ) • e 0) ∧
      (HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 1) = (3 : ℝ) • e 1) ∧
      HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 0) ≠
        HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 1) :=
  ⟨witness_fock_e0, witness_fock_e1, by
    intro h
    have h2 := congrArg (fun x : Orb => x 0 0) h
    rw [witness_fock_e0, witness_fock_e1] at h2
    simp [e] at h2⟩

/-- In the witness the symmetry-adapted matrix of the Fock operator is `diag(2, 3)`:
block diagonal, with a different orbital energy in each symmetry block. -/
theorem witness_fockMatrix_diag (p q : Label Loc) :
    fockMatrix witnessModel p q = (if p = q then (if q.1 = 0 then (2 : ℝ) else 3) else 0) := by
  rcases label_eq p with ⟨s, rfl⟩
  rcases label_eq q with ⟨i, rfl⟩
  rw [witness_fockMatrix]
  by_cases hsi : s = i
  · subst hsi
    simp
  · simp [hsi]

/-- In the basis changed by `T0` the orbital energy `3` of the witness is still
attained (by the coefficient vector `(-1, 1)`): a symmetry-adapted basis change
preserves the orbital energies. -/
theorem witness_basis_change_statement :
    SYMBLK.IsGenEigenpair (T0ᵀ * fockMatrix witnessModel * T0)
      (T0ᵀ * (1 : Matrix (Label Loc) (Label Loc) ℝ) * T0)
      (fun q => if q = ⟨0, 0⟩ then (-1 : ℝ) else 1) 3 :=
  witness_basis_change

/-! ## Compatibility boundary -/

/-- **Compatibility boundary / exclusion point.** The model `brokenModel` has the
same one-electron, Coulomb and exchange operators as the witness (so the two
operator-level bridge premises hold), but its single occupied orbital `e 0 + e 1`
is not symmetry-adapted. Then the occupied set is not symmetry-complete, the Fock
operator is not point-group invariant, and its symmetry-adapted matrix has a
non-vanishing matrix element between the two blocks. Hence the symmetry-completeness
premise is essential: without it the right endpoint's hypotheses fail and the
decoupling conclusion is false, not merely unproved. -/
theorem compatibility_boundary :
    SCFSymmetryBridge brokenModel rho ∧
    ¬ SymmetryComplete brokenModel rho (HFSCF.HFModel.orbital brokenModel) ∧
    ¬ SYMBLK.IsPointGroupInvariant rho
      (HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel)) ∧
    ¬ SYMBLK.IsBlockDiagonal (irrepLabel Loc)
      (SYMBLK.matrixOfOperator
        (HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel))) :=
  ⟨brokenBridge, broken_not_symmetryComplete, broken_not_invariant, broken_not_blockDiagonal⟩

/-- The cross-block matrix element of the boundary model is explicit:
`⟨χ₁ | f̂ | χ₀⟩ = −1 ≠ 0`. -/
lemma broken_crossElement :
    SYMBLK.matrixOfOperator (HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel))
      (⟨1, 0⟩ : Label Loc) ⟨0, 0⟩ = (-1 : ℝ) := by
  rw [SYMBLK.matrixOfOperator_apply, adaptedBasisVec_e, broken_fock_e0]
  simp [e]

end ChemRelation
