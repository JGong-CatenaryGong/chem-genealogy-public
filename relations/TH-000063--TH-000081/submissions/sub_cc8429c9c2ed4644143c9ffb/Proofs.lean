/-
  ChemRelation — Proofs.

  Technical lemmas for the relation probe between TH-000063 (`SYMBLK`, left
  endpoint) and TH-000081 (`ALTPT`, right endpoint).

  The accepted declarations of both endpoints are used verbatim through the
  interface copies `Proofs.LeftInterface` and `Proofs.RightInterface`:

  * left: `SYMBLK.IsBlockDiagonal`, `SYMBLK.IsGenEigenpair`, `SYMBLK.blockSub`,
    `SYMBLK.pointGroupAction`, `SYMBLK.IsPointGroupInvariant`,
    `SYMBLK.matrixOfOperator`; theorems `SYMBLK.secular_block_decoupling`,
    `SYMBLK.block_component_definite_symmetry`, `SYMBLK.basis_change_spectrum_invariant`,
    `SYMBLK.hamiltonian_block_diagonal`, `SYMBLK.genEigen_block_to_full`;
  * right: `ALTPT.AlternantFramework`, `ALTPT.huckelMatrix`, `ALTPT.signMatrix`,
    `ALTPT.signOn`, `ALTPT.IsPiEnergy`, `ALTPT.HasNontrivialOrbital`; theorems
    `ALTPT.alternant_orbital_pairing`, `ALTPT.alternant_sign_conjugation`,
    `ALTPT.hneg`, `ALTPT.mul_signMatrix_eq`, `ALTPT.signMatrix_mul_self`,
    `ALTPT.exists_nontrivial_orbital_pairing`, `ALTPT.isPiEnergy_iff_exists_nontrivialOrbital`.

  Content:

  1. the bridge premises are discharged by the accepted declarations;
  2. **`pairing_of_basisChange`**: from the left endpoint's basis-change
     invariance and the reflection identity of the sign matrix, the pairing
     theorem follows (`rightPairingStatement_of_basisChange`);
  3. the zero-overlap dictionary between `SYMBLK.IsGenEigenpair` with `S = 1` and
     the right endpoint's orbital equation;
  4. the odd / even structure of the Hückel Hamiltonian with respect to the
     bipartition, and the block diagonality of the even part `K²`;
  5. **`piEnergy_iff_sublatticeBlocks`**: the composition of the left endpoint's
     block decoupling with the right endpoint's pairing theorem;
  6. the alternating `ℤ₂` action: `blockOp F M` is an invariant operator whenever `M`
     commutes with the sign matrix and its symmetry-adapted matrix is `M`; the left
     endpoint's selection rule `SYMBLK.hamiltonian_block_diagonal` applies to the even
     part in the minimal regime (one atom per sublattice), while the irreducibility
     hypothesis fails as soon as a sublattice carries two atoms.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.Module

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix

/-! ## 1. The bridge premises are discharged by the accepted declarations -/

section Bridge
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- BP1 holds: this is the left endpoint's `SYMBLK.basis_change_spectrum_invariant`. -/
theorem basisChangeInvarianceOn (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BasisChangeInvarianceOn ι :=
  fun {H S T T'} h1 h2 c μ => SYMBLK.basis_change_spectrum_invariant h1 h2 c μ

/-- BP2: the sign matrix is symmetric (it is diagonal). -/
theorem signMatrix_symm (F : ALTPT.AlternantFramework V) :
    (ALTPT.signMatrix F)ᵀ = ALTPT.signMatrix F := by
  simp [ALTPT.signMatrix, Matrix.diagonal_transpose]

/-- **BP3: reflection identity.** Conjugating the Hückel matrix by the bipartition sign
matrix reflects it about the site energy: $D\hat H(\alpha,\beta)D = 2\alpha\mathbf{1} - \hat H(\alpha,\beta)$
(because $D\hat H(\alpha,\beta)D = \hat H(\alpha,-\beta)$ and $\hat H(\alpha,-\beta) = 2\alpha\mathbf{1}-\hat H(\alpha,\beta)$). -/
theorem reflection (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    (ALTPT.signMatrix F)ᵀ * ALTPT.huckelMatrix F α β * ALTPT.signMatrix F =
      (2 * α) • (1 : Matrix V V ℝ) - ALTPT.huckelMatrix F α β := by
  rw [signMatrix_symm, ALTPT.alternant_sign_conjugation, ALTPT.hneg]

/-- The right endpoint's statement is of course provable by the right endpoint itself;
this records that `RightPairingStatement` is exactly the statement of
`ALTPT.alternant_orbital_pairing`. -/
theorem rightPairingStatement_self (V : Type*) [Fintype V] [DecidableEq V] :
    RightPairingStatement V :=
  ALTPT.alternant_orbital_pairing

/-- All bridge premises hold for every alternant framework: BP1 is the left endpoint's
theorem, BP2 and BP3 are the right endpoint's theorems. -/
theorem bridgePremises (F : ALTPT.AlternantFramework V) (α β : ℝ) : BridgePremises F α β where
  basisChangeInvariance := basisChangeInvarianceOn V
  signMatrix_symmetric := signMatrix_symm F
  signMatrix_involution := ALTPT.signMatrix_mul_self F
  reflection := reflection F α β

end Bridge

/-! ## 2. The pairing theorem follows from basis-change invariance -/

section Implication
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reflected Hamiltonian `2α • 1 − H` has the reflected eigenvalues. -/
theorem reflected_eq (H : Matrix ι ι ℝ) (α μ : ℝ) (c : ι → ℝ) :
    ((2 * α) • (1 : Matrix ι ι ℝ) - H) *ᵥ c = (2 * α - μ) • c ↔ H *ᵥ c = μ • c := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    rw [sub_smul, sub_right_inj] at h
    exact h
  · intro h
    rw [h, sub_smul]

/-- **The implication in abstract form.** Let `D` be a symmetric involutive change of
basis that reflects `H` about `α` (`Dᵀ H D = 2α • 1 − H`). If the generalized spectrum is
invariant under invertible changes of basis (the statement of the left endpoint's
`SYMBLK.basis_change_spectrum_invariant`, taken here as the hypothesis `hL`), then `c` is
an eigenvector of `H` with eigenvalue `E` if and only if `D c` is an eigenvector with the
reflected eigenvalue `2α − E`. This is the right endpoint's pairing theorem, derived from
the left endpoint's basis-change invariance. -/
theorem pairing_of_basisChange (H : Matrix ι ι ℝ) (α : ℝ)
    (D : Matrix ι ι ℝ) (hDD : D * D = 1) (hDsym : Dᵀ = D)
    (hrefl : Dᵀ * H * D = (2 * α) • (1 : Matrix ι ι ℝ) - H)
    (hL : BasisChangeInvarianceOn ι) (E : ℝ) (c : ι → ℝ) :
    H *ᵥ c = E • c ↔ H *ᵥ (D *ᵥ c) = (2 * α - E) • (D *ᵥ c) := by
  have hS : Dᵀ * (1 : Matrix ι ι ℝ) * D = 1 := by
    rw [Matrix.mul_one, hDsym, hDD]
  have key : ∀ (c' : ι → ℝ) (μ : ℝ),
      (H *ᵥ c' = μ • c' ∧ c' ≠ 0) ↔
        (H *ᵥ (D *ᵥ c') = (2 * α - μ) • (D *ᵥ c') ∧ D *ᵥ c' ≠ 0) := by
    intro c' μ
    have h := reflected_eq H α μ c'
    have h' := hL (H := H) (S := 1) (T := D) (T' := D) hDD hDD c' (2 * α - μ)
    rw [hS, hrefl] at h'
    unfold SYMBLK.IsGenEigenpair at h'
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at h'
    rw [h] at h'
    exact h'
  constructor
  · intro hE
    by_cases h0 : c = 0
    · rw [h0]
      simp
    · exact ((key c E).mp ⟨hE, h0⟩).1
  · intro hE'
    by_cases h0 : D *ᵥ c = 0
    · have hc : c = 0 :=
        calc c = (D * D) *ᵥ c := by rw [hDD, Matrix.one_mulVec]
          _ = D *ᵥ (D *ᵥ c) := (Matrix.mulVec_mulVec c D D).symm
          _ = D *ᵥ 0 := by rw [h0]
          _ = 0 := Matrix.mulVec_zero D
      rw [hc]
      simp
    · have h := (key (D *ᵥ c) (2 * α - E)).mp ⟨hE', h0⟩
      have hscal : 2 * α - (2 * α - E) = E := by ring
      rw [hscal] at h
      have hD : D *ᵥ (D *ᵥ c) = c := by
        rw [Matrix.mulVec_mulVec c D D, hDD, Matrix.one_mulVec]
      rw [hD] at h
      exact h.1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The right endpoint's primary statement follows from the left endpoint's basis-change
invariance.** Given BP1 (basis-change invariance on the atom index type) and the
reflection identity of the bipartition sign matrix (BP2, BP3 — theorems of the right
endpoint), the right endpoint's pairing theorem `ALTPT.alternant_orbital_pairing` holds:
taking the change of basis `T = D` in the left endpoint's theorem, the conjugated
pencil is `(2α • 1 − H, 1)`, the reflected Hückel Hamiltonian, and it has the same
generalized eigenpairs as `(H, 1)`. -/
theorem rightPairingStatement_of_basisChange (hL : BasisChangeInvarianceOn V) :
    RightPairingStatement V := by
  intro F α β lam c c' hc' hc
  have hc'eq : c' = ALTPT.signMatrix F *ᵥ c := by
    funext r
    rw [hc' r, ALTPT.signMatrix_mulVec_apply]
  rw [hc'eq]
  have h := (pairing_of_basisChange (ALTPT.huckelMatrix F α β) α (ALTPT.signMatrix F)
    (ALTPT.signMatrix_mul_self F) (signMatrix_symm F) (reflection F α β) hL
    (α + lam * β) c).mp hc
  rw [h]
  congr 1
  ring

/-- The energy form of the pairing theorem, from the bridge premises. -/
theorem pairingEnergy_of_bridgePremises (F : ALTPT.AlternantFramework V) (α β : ℝ) (B : BridgePremises F α β)
    (E : ℝ) (c : V → ℝ) :
    ALTPT.huckelMatrix F α β *ᵥ c = E • c ↔
      ALTPT.huckelMatrix F α β *ᵥ (ALTPT.signMatrix F *ᵥ c) =
        (2 * α - E) • (ALTPT.signMatrix F *ᵥ c) :=
  pairing_of_basisChange _ α _ B.signMatrix_involution B.signMatrix_symmetric B.reflection
    B.basisChangeInvariance E c

end Implication

/-! ## 3. The zero-overlap dictionary -/

section Dictionary
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- With a unit overlap matrix the left endpoint's generalized eigenpair is an ordinary
eigenpair with a nonzero coefficient vector. -/
theorem isGenEigenpair_one_iff (H : Matrix ι ι ℝ) (c : ι → ℝ) (μ : ℝ) :
    SYMBLK.IsGenEigenpair H 1 c μ ↔ (H *ᵥ c = μ • c ∧ c ≠ 0) := by
  unfold SYMBLK.IsGenEigenpair
  rw [Matrix.one_mulVec]

/-- The unit overlap matrix is block diagonal for any symmetry label: the left
endpoint's premise gap on the overlap matrix (block diagonality of `S`) is discharged in
the zero-overlap Hückel model. -/
theorem one_blockDiagonal (b : ι → σ) : SYMBLK.IsBlockDiagonal b (1 : Matrix ι ι ℝ) := by
  intro i j hij
  rw [Matrix.one_apply]
  have hne : i ≠ j := fun h => hij (by rw [h])
  simp [hne]

/-- The diagonal block of the unit matrix is the unit matrix of the block. -/
theorem blockSub_one (b : ι → σ) (s : σ) :
    SYMBLK.blockSub b (1 : Matrix ι ι ℝ) s = 1 := by
  ext i j
  simp only [SYMBLK.blockSub, Matrix.one_apply, Subtype.ext_iff]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Dictionary.** A π orbital energy of the alternant framework (a root of the
zero-overlap secular determinant) is exactly an eigenvalue of the pencil `(H, 1)` in the
left endpoint's sense: `ALTPT.huckelMatrix F α β` is the Hamiltonian matrix `H`, the
overlap matrix `S` is `1` (zero overlap), and the orbital energy `E` is the eigenvalue. -/
theorem isPiEnergy_iff_genEigenpair (F : ALTPT.AlternantFramework V) (α β E : ℝ) :
    ALTPT.IsPiEnergy F α β E ↔
      ∃ c : V → ℝ, SYMBLK.IsGenEigenpair (ALTPT.huckelMatrix F α β) 1 c E := by
  rw [ALTPT.isPiEnergy_iff_exists_nontrivialOrbital]
  constructor
  · rintro ⟨c, hc0, hc⟩
    exact ⟨c, (isGenEigenpair_one_iff _ _ _).mpr ⟨hc, hc0⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨he, hn⟩ := (isGenEigenpair_one_iff _ _ _).mp hc
    exact ⟨c, hn, he⟩

end Dictionary

/-! ## 4. Odd and even structure of the Hückel Hamiltonian -/

section OddEven
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem huckel_mul_signMatrix (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    ALTPT.huckelMatrix F α β * ALTPT.signMatrix F =
      (2 * α) • ALTPT.signMatrix F - ALTPT.signMatrix F * ALTPT.huckelMatrix F α β := by
  have h := ALTPT.mul_signMatrix_eq F α β
  rw [ALTPT.hneg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
  exact h

theorem oddPart_mulVec (F : ALTPT.AlternantFramework V) (α β : ℝ) (c : V → ℝ) :
    oddPart F α β *ᵥ c = ALTPT.huckelMatrix F α β *ᵥ c - α • c := by
  rw [oddPart, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem huckel_mulVec (F : ALTPT.AlternantFramework V) (α β : ℝ) (c : V → ℝ) :
    ALTPT.huckelMatrix F α β *ᵥ c = oddPart F α β *ᵥ c + α • c := by
  rw [oddPart_mulVec]
  abel

theorem evenPart_mulVec (F : ALTPT.AlternantFramework V) (α β : ℝ) (c : V → ℝ) :
    evenPart F α β *ᵥ c = oddPart F α β *ᵥ (oddPart F α β *ᵥ c) :=
  (Matrix.mulVec_mulVec c _ _).symm

/-- **Anticommutation.** The odd part changes sign under the bipartition involution:
$K D = -(D K)$. -/
theorem oddPart_mul_signMatrix (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    oddPart F α β * ALTPT.signMatrix F = -(ALTPT.signMatrix F * oddPart F α β) := by
  have h := huckel_mul_signMatrix F α β
  have h2 : (2 * α) • ALTPT.signMatrix F =
      α • ALTPT.signMatrix F + α • ALTPT.signMatrix F := by
    rw [(smul_smul 2 α (ALTPT.signMatrix F)).symm, two_smul]
  have e1 : oddPart F α β * ALTPT.signMatrix F =
      (2 * α) • ALTPT.signMatrix F - ALTPT.signMatrix F * ALTPT.huckelMatrix F α β
        - α • ALTPT.signMatrix F := by
    rw [oddPart, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h]
  have e2 : ALTPT.signMatrix F * oddPart F α β =
      ALTPT.signMatrix F * ALTPT.huckelMatrix F α β - α • ALTPT.signMatrix F := by
    rw [oddPart, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [e1, e2, h2]
  abel

/-- **The even part commutes with the bipartition involution**: $K^2 D = D K^2$. In the
left endpoint's vocabulary, `K²` is an invariant operator for the alternating action. -/
theorem evenPart_mul_signMatrix (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    evenPart F α β * ALTPT.signMatrix F = ALTPT.signMatrix F * evenPart F α β := by
  have h := oddPart_mul_signMatrix F α β
  unfold evenPart
  rw [Matrix.mul_assoc (oddPart F α β) (oddPart F α β) (ALTPT.signMatrix F), h,
    Matrix.mul_neg, ← Matrix.mul_assoc (oddPart F α β) (ALTPT.signMatrix F) (oddPart F α β),
    h, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc (ALTPT.signMatrix F) (oddPart F α β) (oddPart F α β)]

theorem signOn_mul_of_ne_side (F : ALTPT.AlternantFramework V) {i j : V}
    (h : F.side i ≠ F.side j) : ALTPT.signOn F i * ALTPT.signOn F j = -1 := by
  unfold ALTPT.signOn
  cases hi : F.side i <;> cases hj : F.side j <;> simp_all

/-- Entrywise, `D M D` scales the `(i,j)` entry by `d_i d_j`. -/
lemma conj_diagonal_apply (d : V → ℝ) (M : Matrix V V ℝ) (i j : V) :
    (diagonal d * M * diagonal d) i j = d i * M i j * d j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **Block diagonality of the even part.** Since `K²` commutes with the sign matrix,
$K^2 = D K^2 D$, and the `(i,j)` entry carries the factor $d_i d_j = -1$ whenever `i` and
`j` lie in different sublattices. Hence $K^2$ has no matrix elements between the two
sublattices: the left endpoint's `IsBlockDiagonal` holds for the even part with the
sublattice label. -/
theorem evenPart_blockDiagonal (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    SYMBLK.IsBlockDiagonal F.side (evenPart F α β) := by
  have hconj : evenPart F α β = ALTPT.signMatrix F * evenPart F α β * ALTPT.signMatrix F := by
    rw [← evenPart_mul_signMatrix, Matrix.mul_assoc, ALTPT.signMatrix_mul_self, Matrix.mul_one]
  intro i j hij
  have h := congrFun (congrFun hconj i) j
  simp only [ALTPT.signMatrix] at h
  rw [conj_diagonal_apply] at h
  have hsign := signOn_mul_of_ne_side F hij
  have h' : evenPart F α β i j * (-1) = evenPart F α β i j :=
    calc evenPart F α β i j * (-1)
        = evenPart F α β i j * (ALTPT.signOn F i * ALTPT.signOn F j) := by rw [hsign]
      _ = ALTPT.signOn F i * evenPart F α β i j * ALTPT.signOn F j := by ring
      _ = evenPart F α β i j := h.symm
  linarith

/-- Entrywise form of the odd part: zero on the diagonal, `β` on a bond, zero elsewhere. -/
theorem oddPart_apply (F : ALTPT.AlternantFramework V) (α β : ℝ) (i j : V) :
    oddPart F α β i j = if i = j then 0 else if F.bond i j then β else 0 := by
  rw [oddPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ALTPT.huckelMatrix_apply]
  by_cases hij : i = j <;> simp [hij]

/-- **Odd structure.** The odd part has no matrix element inside one sublattice. -/
theorem oddPart_eq_of_same_side (F : ALTPT.AlternantFramework V) (α β : ℝ) {i j : V}
    (h : F.side i = F.side j) : oddPart F α β i j = 0 := by
  rw [oddPart_apply]
  by_cases hij : i = j
  · simp [hij]
  · have hb : ¬ F.bond i j := fun hbond => ALTPT.AlternantFramework.bond_cross F hbond h
    simp [hij, hb]

/-- Classification of the Hückel matrix elements by sublattice label: inside one
sublattice only the diagonal `α` survives; between the sublattices `β` on a bond. -/
theorem huckelMatrix_apply' (F : ALTPT.AlternantFramework V) (α β : ℝ) (i j : V) :
    ALTPT.huckelMatrix F α β i j =
      if F.side i = F.side j then (if i = j then α else 0)
      else if F.bond i j then β else 0 := by
  rw [ALTPT.huckelMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases h : F.side i = F.side j
    · have hb : ¬ F.bond i j := fun hbond => ALTPT.AlternantFramework.bond_cross F hbond h
      simp [hij, hb]
    · simp [hij, h]

/-- **Compatibility boundary.** The Hückel matrix itself is block diagonal with respect to
the sublattice label only in the degenerate regime: no bond, or `β = 0`. In the regime of
the pairing theorem (a bonded alternant system with `β ≠ 0`) the Hamiltonian is *not* block
diagonal — the block-decoupling theorem of the left endpoint does not apply to `H` itself
but to its even part `K²`. -/
theorem huckelBlockDiagonal_iff (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    SYMBLK.IsBlockDiagonal F.side (ALTPT.huckelMatrix F α β) ↔
      (β = 0 ∨ ¬ ∃ i j : V, F.bond i j) := by
  constructor
  · intro h
    by_cases hb : β = 0
    · exact Or.inl hb
    · right
      rintro ⟨i, j, hbond⟩
      have hne : F.side i ≠ F.side j := ALTPT.AlternantFramework.bond_cross F hbond
      have hij : i ≠ j := fun heq => ALTPT.AlternantFramework.bond_irrefl F i (heq ▸ hbond)
      have h1 := h i j hne
      rw [ALTPT.huckelMatrix_apply] at h1
      simp [hij, hbond] at h1
      exact hb h1
  · rintro (hb | hb) i j hne
    · have hij : i ≠ j := fun heq => hne (by rw [heq])
      rw [ALTPT.huckelMatrix_apply]
      simp [hij, hb]
    · have hij : i ≠ j := fun heq => hne (by rw [heq])
      have hnb : ¬ F.bond i j := fun hbond => hb ⟨i, j, hbond⟩
      rw [ALTPT.huckelMatrix_apply]
      simp [hij, hnb]

end OddEven

/-! ## 5. Composition of block decoupling with the pairing theorem -/

section Composition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `c` is a nonzero eigenvector of `K²` with eigenvalue `λ²`, then `H = K + α` has a
nonzero eigenvector with eigenvalue `α + λ` or one with eigenvalue `α − λ`: take
`λ c + K c` or `λ c − K c` (at least one of them is nonzero). -/
theorem orbit_of_square {K H : Matrix V V ℝ} {α : ℝ}
    (hHK : ∀ x : V → ℝ, H *ᵥ x = K *ᵥ x + α • x)
    {c : V → ℝ} {lam : ℝ} (hsq : K *ᵥ (K *ᵥ c) = lam ^ 2 • c) (hc : c ≠ 0) :
    (∃ w : V → ℝ, w ≠ 0 ∧ H *ᵥ w = (α + lam) • w) ∨
      (∃ w : V → ℝ, w ≠ 0 ∧ H *ᵥ w = (α - lam) • w) := by
  by_cases hl0 : lam = 0
  · subst hl0
    by_cases hy : K *ᵥ c = 0
    · left
      refine ⟨c, hc, ?_⟩
      rw [hHK c, hy]
      simp
    · left
      refine ⟨K *ᵥ c, hy, ?_⟩
      rw [hHK (K *ᵥ c), hsq]
      simp
  · by_cases hp : lam • c + K *ᵥ c = 0
    · right
      have hne : lam • c - K *ᵥ c ≠ 0 := by
        intro h0
        have hsum : (lam • c + K *ᵥ c) + (lam • c - K *ᵥ c) = lam • c + lam • c := by abel
        have h2 : (2 : ℝ) • lam • c = 0 := by
          rw [two_smul, ← hsum, hp, h0, add_zero]
        rcases smul_eq_zero.mp h2 with h2' | h2'
        · norm_num at h2'
        rcases smul_eq_zero.mp h2' with hl | hc0
        · exact hl0 hl
        · exact hc hc0
      refine ⟨lam • c - K *ᵥ c, hne, ?_⟩
      rw [hHK (lam • c - K *ᵥ c), Matrix.mulVec_sub, Matrix.mulVec_smul, hsq]
      module
    · left
      refine ⟨lam • c + K *ᵥ c, hp, ?_⟩
      rw [hHK (lam • c + K *ᵥ c), Matrix.mulVec_add, Matrix.mulVec_smul, hsq]
      module

/-- **Composition of the left endpoint's block decoupling with the right endpoint's pairing
theorem.** For an alternant framework, `E` is a π orbital energy if and only if
$(E-\alpha)^2$ is an eigenvalue of one of the two sublattice blocks of the even part
$K^2 = (\hat H-\alpha\mathbf{1})^2$ (with unit overlap).

* Forward: an orbital at energy `E` is an eigenvector of `K²` with eigenvalue
  `(E − α)²`, and the left endpoint's `SYMBLK.secular_block_decoupling` turns it into an
  eigenvector of a sublattice block.
* Backward: a block eigenvector of `K²` with eigenvalue `(E − α)²` gives, by the sign
  argument `orbit_of_square`, an orbital at `α + λ = E` or at `α − λ = 2α − E` with
  `λ = E − α`; the right endpoint's pairing theorem `ALTPT.exists_nontrivial_orbital_pairing`
  then gives an orbital at `E`. -/
theorem piEnergy_iff_sublatticeBlocks (F : ALTPT.AlternantFramework V) (α β E : ℝ) :
    ALTPT.IsPiEnergy F α β E ↔
      ∃ s : Bool, ∃ cs : {i // F.side i = s} → ℝ,
        SYMBLK.IsGenEigenpair (SYMBLK.blockSub F.side (evenPart F α β) s)
          (SYMBLK.blockSub F.side (1 : Matrix V V ℝ) s) cs ((E - α) ^ 2) := by
  rw [isPiEnergy_iff_genEigenpair]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨he, hn⟩ := (isGenEigenpair_one_iff _ _ _).mp hc
    have hK : oddPart F α β *ᵥ c = (E - α) • c := by
      rw [oddPart_mulVec, he, sub_smul]
    have hK2 : SYMBLK.IsGenEigenpair (evenPart F α β) 1 c ((E - α) ^ 2) := by
      rw [isGenEigenpair_one_iff]
      refine ⟨?_, hn⟩
      rw [evenPart_mulVec, hK, Matrix.mulVec_smul, hK, smul_smul, pow_two]
    exact SYMBLK.secular_block_decoupling F.side (evenPart_blockDiagonal F α β)
      (one_blockDiagonal F.side) _ |>.mp ⟨c, hK2⟩
  · rintro ⟨s, cs, hcs⟩
    obtain ⟨he, hn⟩ := (isGenEigenpair_one_iff _ _ _).mp
      (SYMBLK.genEigen_block_to_full F.side (evenPart_blockDiagonal F α β)
        (one_blockDiagonal F.side) hcs)
    rw [evenPart_mulVec] at he
    rcases orbit_of_square (hHK := huckel_mulVec F α β) (K := oddPart F α β) he hn with
      ⟨w, hw0, hw⟩ | ⟨w, hw0, hw⟩
    · refine ⟨w, (isGenEigenpair_one_iff _ _ _).mpr ⟨?_, hw0⟩⟩
      rw [hw]
      congr 1
      ring
    · have h2 : ALTPT.HasNontrivialOrbital F α β (2 * α - E) := by
        refine ⟨w, hw0, ?_⟩
        show ALTPT.huckelMatrix F α β *ᵥ w = (2 * α - E) • w
        rw [hw]
        congr 1
        ring
      obtain ⟨w', hw'0, hw'E⟩ := (ALTPT.exists_nontrivial_orbital_pairing F α β E).mpr h2
      exact ⟨w', (isGenEigenpair_one_iff _ _ _).mpr ⟨hw'E, hw'0⟩⟩

/-- The spectral pairing theorem in energy form, through the zero-overlap dictionary. -/
theorem piEnergy_pairing (F : ALTPT.AlternantFramework V) (α β : ℝ) :
    ∀ E : ℝ, ALTPT.IsPiEnergy F α β E ↔ ALTPT.IsPiEnergy F α β (2 * α - E) := by
  intro E
  rw [isPiEnergy_iff_genEigenpair, isPiEnergy_iff_genEigenpair]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨he, hn⟩ := (isGenEigenpair_one_iff _ _ _).mp hc
    obtain ⟨w, hw0, hw⟩ := (ALTPT.exists_nontrivial_orbital_pairing F α β E).mp ⟨c, hn, he⟩
    exact ⟨w, (isGenEigenpair_one_iff _ _ _).mpr ⟨hw, hw0⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨he, hn⟩ := (isGenEigenpair_one_iff _ _ _).mp hc
    obtain ⟨w, hw0, hw⟩ := (ALTPT.exists_nontrivial_orbital_pairing F α β E).mpr ⟨c, hn, he⟩
    exact ⟨w, (isGenEigenpair_one_iff _ _ _).mpr ⟨hw, hw0⟩⟩

/-- Every orbital at energy `E` decomposes into sublattice components that are zero or
eigenvectors of the sublattice block of `K²` with eigenvalue `(E − α)²` (definite
sublattice labels): the left endpoint's `SYMBLK.block_component_definite_symmetry`
applied to the even part. -/
theorem definiteSublatticeLabels (F : ALTPT.AlternantFramework V) (α β : ℝ) (E : ℝ)
    {c : V → ℝ} (hc : c ≠ 0) (h : ALTPT.orbitalEquation F α β E c) :
    ∀ s : Bool, (fun j : {i // F.side i = s} => c j.1) = 0 ∨
      SYMBLK.IsGenEigenpair (SYMBLK.blockSub F.side (evenPart F α β) s)
        (SYMBLK.blockSub F.side (1 : Matrix V V ℝ) s) (fun j => c j.1) ((E - α) ^ 2) := by
  have hK : oddPart F α β *ᵥ c = (E - α) • c := by
    rw [oddPart_mulVec, h, sub_smul]
  have hK2 : SYMBLK.IsGenEigenpair (evenPart F α β) 1 c ((E - α) ^ 2) := by
    rw [isGenEigenpair_one_iff]
    refine ⟨?_, hc⟩
    rw [evenPart_mulVec, hK, Matrix.mulVec_smul, hK, smul_smul, pow_two]
  exact SYMBLK.block_component_definite_symmetry F.side (evenPart_blockDiagonal F α β)
    (one_blockDiagonal F.side) hK2

end Composition


/-! ## 6. The alternating action and the scope of the selection rule -/

section Alternating
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (F : ALTPT.AlternantFramework V)

@[simp] lemma altRep_apply (s : Bool) (g : AltGroup) (x : Sublattice F s → ℝ) :
    altRep F s g x = altChar s g • x := rfl

@[simp] lemma altChar_id (s : Bool) : altChar s AltGroup.id = 1 := by cases s <;> rfl

@[simp] lemma altChar_true (g : AltGroup) : altChar true g = 1 := by cases g <;> rfl

@[simp] lemma altChar_false_flip : altChar false AltGroup.flip = -1 := rfl

lemma adaptedBasisVec_self (q : Σ s, Sublattice F s) :
    SYMBLK.adaptedBasisVec q q.1 q.2 = (1 : ℝ) := by
  simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply]

/-- The symmetry-adapted basis vector `q` vanishes outside its own block and index. -/
lemma adaptedBasisVec_ne (s : Bool) (j : Sublattice F s) (q : Σ s, Sublattice F s)
    (hq : q ≠ ⟨s, j⟩) : SYMBLK.adaptedBasisVec q s j = 0 := by
  rcases q with ⟨s', j'⟩
  by_cases hs : s = s'
  · subst hs
    have hj : j' ≠ j := fun h => hq (by rw [h])
    simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply, Pi.single_eq_of_ne hj.symm]
  · simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply, Pi.single_eq_of_ne hs]

/-- The symmetry-adapted basis vector of the atom `i`, evaluated at `i`. -/
lemma adaptedBasisVec_one (i : V) :
    SYMBLK.adaptedBasisVec (⟨F.side i, ⟨i, rfl⟩⟩ : Σ s, Sublattice F s) (F.side i)
      (⟨i, rfl⟩ : Sublattice F (F.side i)) = (1 : ℝ) := by
  simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply]

/-- The symmetry-adapted basis vector of the atom `i`, evaluated at another atom `k ≠ i`. -/
lemma adaptedBasisVec_zero (i k : V) (h : i ≠ k) :
    SYMBLK.adaptedBasisVec (⟨F.side i, ⟨i, rfl⟩⟩ : Σ s, Sublattice F s) (F.side k)
      (⟨k, rfl⟩ : Sublattice F (F.side k)) = (0 : ℝ) :=
  adaptedBasisVec_ne F (F.side k) ⟨k, rfl⟩ ⟨F.side i, ⟨i, rfl⟩⟩
    (fun heq => h (congrArg (fun q : Σ s, Sublattice F s => (q.2 : V)) heq))

/-- **The matrix of `blockOp F M` in the left endpoint's symmetry-adapted basis is `M` itself.** -/
theorem matrixOfOperator_blockOp (M : Matrix V V ℝ) (p q : Σ s, Sublattice F s) :
    SYMBLK.matrixOfOperator (blockOp F M) p q = M p.2 q.2 := by
  obtain ⟨_, i, rfl⟩ := p
  obtain ⟨_, j, rfl⟩ := q
  rw [SYMBLK.matrixOfOperator_apply]
  show ∑ k : V, M i k *
      SYMBLK.adaptedBasisVec (⟨F.side j, ⟨j, rfl⟩⟩ : Σ s, Sublattice F s) (F.side k)
        (⟨k, rfl⟩ : Sublattice F (F.side k)) = M i j
  rw [Finset.sum_eq_single j]
  · rw [adaptedBasisVec_one, mul_one]
  · intro k _ hk
    rw [adaptedBasisVec_zero F j k hk.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Flattening of a block vector into an atom-indexed coefficient vector. -/
def flatten (x : ∀ s, Sublattice F s → ℝ) : V → ℝ :=
  fun i => x (F.side i) ⟨i, rfl⟩

lemma blockOp_apply' (M : Matrix V V ℝ) (x : ∀ s, Sublattice F s → ℝ) (s : Bool)
    (i : Sublattice F s) : blockOp F M x s i = (M *ᵥ flatten F x) i.1 := rfl

lemma flatten_pointGroupAction (x : ∀ s, Sublattice F s → ℝ) (g : AltGroup) :
    flatten F (SYMBLK.pointGroupAction (altRep F) g x) =
      Matrix.diagonal (fun i => altChar (F.side i) g) *ᵥ flatten F x := by
  funext i
  simp [flatten, Matrix.mulVec_diagonal]

lemma diagonal_altChar_flip : Matrix.diagonal (fun i => altChar (F.side i) AltGroup.flip) =
    ALTPT.signMatrix F := by
  ext i j
  simp only [ALTPT.signMatrix, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    cases h : F.side i <;> simp [ALTPT.signOn, h]
  · simp [hij]

/-- **`blockOp F M` is an invariant operator as soon as `M` commutes with the sign matrix.** -/
theorem blockOp_invariant_of_commute (M : Matrix V V ℝ)
    (hM : M * ALTPT.signMatrix F = ALTPT.signMatrix F * M) :
    SYMBLK.IsPointGroupInvariant (altRep F) (blockOp F M) := by
  intro g
  cases g
  · apply LinearMap.ext
    intro x
    show blockOp F M (SYMBLK.pointGroupAction (altRep F) AltGroup.id x)
      = SYMBLK.pointGroupAction (altRep F) AltGroup.id (blockOp F M x)
    simp
  · apply LinearMap.ext
    intro x
    show blockOp F M (SYMBLK.pointGroupAction (altRep F) AltGroup.flip x)
      = SYMBLK.pointGroupAction (altRep F) AltGroup.flip (blockOp F M x)
    funext s i
    obtain ⟨k, rfl⟩ := i
    show blockOp F M (SYMBLK.pointGroupAction (altRep F) AltGroup.flip x) (F.side k)
        (⟨k, rfl⟩ : Sublattice F (F.side k))
      = altChar (F.side k) AltGroup.flip • blockOp F M x (F.side k) ⟨k, rfl⟩
    rw [show blockOp F M (SYMBLK.pointGroupAction (altRep F) AltGroup.flip x) (F.side k)
            (⟨k, rfl⟩ : Sublattice F (F.side k))
          = (M *ᵥ flatten F (SYMBLK.pointGroupAction (altRep F) AltGroup.flip x)) k from rfl,
      show blockOp F M x (F.side k) (⟨k, rfl⟩ : Sublattice F (F.side k))
          = (M *ᵥ flatten F x) k from rfl,
      flatten_pointGroupAction, Matrix.mulVec_mulVec (flatten F x) _ _, diagonal_altChar_flip,
      hM, ← Matrix.mulVec_mulVec (flatten F x) _ _]
    show (Matrix.diagonal (ALTPT.signOn F) *ᵥ (M *ᵥ flatten F x)) k
      = altChar (F.side k) AltGroup.flip * (M *ᵥ flatten F x) k
    rw [Matrix.mulVec_diagonal]
    congr 1
    show ALTPT.signOn F k = altChar (F.side k) AltGroup.flip
    cases h : F.side k <;> simp [ALTPT.signOn, h]

/-- The one-dimensional alternating representations are irreducible. -/
theorem altRep_irreducible_of_unique (s : Bool) [Unique (Sublattice F s)] :
    Representation.IsIrreducible (altRep F s) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hfr : Module.finrank ℝ ((altRep F s).asModule) = 1 := by
    show Module.finrank ℝ (Sublattice F s → ℝ) = 1
    simp
  exact (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one hfr)

/-- The trivial and the sign representation are inequivalent. -/
theorem altRep_inequiv (s t : Bool) (hst : s ≠ t) [Nonempty (Sublattice F s)] :
    ¬ Nonempty ((altRep F s).Equiv (altRep F t)) := by
  rintro ⟨e⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty (Sublattice F s))
  have hx : (Pi.single i (1 : ℝ) : Sublattice F s → ℝ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i
    simp at h1
  have hne : e (Pi.single i (1 : ℝ)) ≠ 0 := fun h0 =>
    hx (e.toLinearEquiv.map_eq_zero_iff.mp h0)
  have h := LinearMap.congr_fun (e.isIntertwining' AltGroup.flip) (Pi.single i (1 : ℝ))
  simp only [LinearMap.comp_apply, altRep_apply, map_smul] at h
  have hzero : (altChar s AltGroup.flip - altChar t AltGroup.flip) •
      (e (Pi.single i (1 : ℝ))) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr h
  rcases smul_eq_zero.mp hzero with hc | hv
  · cases s <;> cases t
    · exact hst rfl
    · norm_num [altChar] at hc
    · norm_num [altChar] at hc
    · exact hst rfl
  · exact hne hv

/-- **The left endpoint's selection rule applied to the even operator.** In the minimal
alternant regime — exactly one atom on each sublattice — the even part `K²` is an
`AltGroup`-invariant operator and the left endpoint's `SYMBLK.hamiltonian_block_diagonal`
yields its block diagonality. -/
theorem evenPart_blockDiagonal_of_selectionRule (α β : ℝ)
    [Unique (Sublattice F true)] [Unique (Sublattice F false)] :
    SYMBLK.IsBlockDiagonal F.side (evenPart F α β) := by
  have hirr : ∀ s, Representation.IsIrreducible (altRep F s) := by
    intro s
    cases s <;> exact altRep_irreducible_of_unique F _
  have hineq : ∀ s t : Bool, s ≠ t → ¬ Nonempty ((altRep F s).Equiv (altRep F t)) := by
    intro s t hst
    cases s <;> cases t
    · simp at hst
    · exact altRep_inequiv F false true hst
    · exact altRep_inequiv F true false hst
    · simp at hst
  have h := SYMBLK.hamiltonian_block_diagonal (altRep F)
    (blockOp_invariant_of_commute F _ (evenPart_mul_signMatrix F α β)) hirr hineq
  intro i j hij
  have h' := h (⟨F.side i, ⟨i, rfl⟩⟩ : Σ s, Sublattice F s)
    (⟨F.side j, ⟨j, rfl⟩⟩ : Σ s, Sublattice F s) (by simpa using hij)
  rwa [matrixOfOperator_blockOp] at h'

/-- **Compatibility boundary for the selection rule.** If a sublattice carries two
distinct atoms, the alternating representation on it is reducible (it is the trivial or the
sign character on a space of dimension at least 2): the irreducibility hypothesis `hirr` of
the left endpoint's `SYMBLK.hamiltonian_block_diagonal` fails, so the selection rule of the
left endpoint does not apply to the bipartition grading of a general alternant framework. -/
theorem altRep_not_irreducible (s : Bool) (i j : Sublattice F s) (hij : i ≠ j) :
    ¬ Representation.IsIrreducible (altRep F s) := by
  intro h
  haveI : Representation.IsIrreducible (altRep F s) := h
  have hx0 : (Pi.single j (1 : ℝ) : Sublattice F s → ℝ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j
    simp at h1
  -- a non-bijective, nonzero endomorphism of the sublattice block
  let g0 : (Sublattice F s → ℝ) →ₗ[ℝ] (Sublattice F s → ℝ) :=
    { toFun := fun x => x i • Pi.single j (1 : ℝ)
      map_add' := fun x y => by
        rw [Pi.add_apply, add_smul]
      map_smul' := fun a x => by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul] }
  let f : Representation.IntertwiningMap (altRep F s) (altRep F s) :=
    { toLinearMap := g0
      isIntertwining' := by
        intro g
        refine LinearMap.ext (fun x => ?_)
        show g0 (altChar s g • x) = altChar s g • g0 x
        exact map_smul g0 _ x }
  have hker : f (Pi.single j (1 : ℝ)) = f 0 := by
    simp [f, g0, Ne.symm hij]
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with hb | h0
  · exact hx0 (hb.1 hker)
  · exact hx0 (by simpa [f, g0] using congrArg (fun g => g (Pi.single i (1 : ℝ))) h0)

end Alternating

end ChemRelation
