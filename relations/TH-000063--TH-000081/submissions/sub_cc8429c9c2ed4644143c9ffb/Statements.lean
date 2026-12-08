/-
  ChemRelation — Statements.

  Main relation declaration `ChemRelation.Result`, its nonempty concrete witness
  `ChemRelation.witness`, and the compatibility-boundary / exclusion-point facts.

  Relation kind: `conditionalComposition` (alternant pairing as a symmetry-adapted
  block statement).

  Reading. The left endpoint TH-000063 proves that a point-group invariant operator has
  no matrix elements between inequivalent irreducible representations, so that the
  generalized secular problem `H C = S C E` decouples into symmetry blocks, and that an
  invertible change of basis leaves the generalized spectrum unchanged. The right endpoint
  TH-000081 proves the pairing theorem of alternant hydrocarbons: the sign rule on the
  two sublattices maps an orbital at `E = α + λβ` to an orbital at `E' = α − λβ`.

  Hypotheses of `ChemRelation.Result`: the bridge record `B : ChemRelation.BridgePremises F α β`
  (BP1 basis-change invariance of the left endpoint, kept as an explicit hypothesis;
  BP2, BP3 the symmetric involutive sign matrix and the reflection identity, which are
  theorems of the right endpoint).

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
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The bundled conclusion of the relation.** For an alternant framework `F` with uniform
Hückel parameters `α`, `β` and zero overlap, under the bridge premises of
`ChemRelation.Result`:

* `pairingEnergy` — the pairing theorem of the right endpoint, derived from the left
  endpoint's basis-change invariance with the change of basis `T = D` (the bipartition sign
  matrix);
* `piEnergyPairing` — the spectral pairing about `α` (the right endpoint's theorem);
* `oddStructure`, `huckelBlockDiagonal_iff` — compatibility boundary: the off-diagonal part
  `K = H − α • 1` of the Hückel matrix is odd with respect to the bipartition, and the
  Hückel matrix itself is block diagonal only in the degenerate regime;
* `evenCommuting`, `evenBlockDiagonal` — the even part `K² = (H − α • 1)²` is invariant
  under the bipartition involution and block diagonal with respect to the sublattice label;
* `overlapBlockDiagonal` — the left endpoint's premise gap on the overlap matrix is
  discharged (zero overlap);
* `secularDecouplingEven`, `definiteSublatticeLabels` — the left endpoint's block
  decoupling and definite-symmetry-label theorems applied to the even part;
* `spectrumFromSublattices` — **the composition product**: `E` is a π orbital energy if and
  only if `(E − α)²` is an eigenvalue of one of the two sublattice blocks of `K²`. -/
structure RelationResult (F : ALTPT.AlternantFramework V) (α β : ℝ) : Prop where
  /-- Pairing theorem (coefficient form): sign reversal on the sublattice B reflects the
  orbital energy about the site energy. -/
  pairingEnergy : ∀ (E : ℝ) (c : V → ℝ),
    ALTPT.huckelMatrix F α β *ᵥ c = E • c ↔
      ALTPT.huckelMatrix F α β *ᵥ (ALTPT.signMatrix F *ᵥ c) =
        (2 * α - E) • (ALTPT.signMatrix F *ᵥ c)
  /-- Spectral pairing about the site energy. -/
  piEnergyPairing : ∀ E : ℝ, ALTPT.IsPiEnergy F α β E ↔ ALTPT.IsPiEnergy F α β (2 * α - E)
  /-- Odd structure: no matrix element of the odd part inside one sublattice. -/
  oddStructure : ∀ i j : V, F.side i = F.side j → oddPart F α β i j = 0
  /-- The Hückel matrix itself is block diagonal w.r.t. the sublattice label only in the
  degenerate regime (no bond or `β = 0`). -/
  huckelBlockDiagonal_iff : SYMBLK.IsBlockDiagonal F.side (ALTPT.huckelMatrix F α β) ↔
    (β = 0 ∨ ¬ ∃ i j : V, F.bond i j)
  /-- The even part commutes with the bipartition involution. -/
  evenCommuting : evenPart F α β * ALTPT.signMatrix F = ALTPT.signMatrix F * evenPart F α β
  /-- The even part is block diagonal with respect to the sublattice label. -/
  evenBlockDiagonal : SYMBLK.IsBlockDiagonal F.side (evenPart F α β)
  /-- The unit overlap matrix is block diagonal for the sublattice label. -/
  overlapBlockDiagonal : SYMBLK.IsBlockDiagonal F.side (1 : Matrix V V ℝ)
  /-- The secular problem of the even part decouples into the two sublattice blocks
  (`SYMBLK.secular_block_decoupling`). -/
  secularDecouplingEven : ∀ μ : ℝ,
    (∃ c : V → ℝ, SYMBLK.IsGenEigenpair (evenPart F α β) 1 c μ) ↔
      ∃ s : Bool, ∃ cs : {i // F.side i = s} → ℝ,
        SYMBLK.IsGenEigenpair (SYMBLK.blockSub F.side (evenPart F α β) s)
          (SYMBLK.blockSub F.side (1 : Matrix V V ℝ) s) cs μ
  /-- Every orbital decomposes into sublattice components of definite label
  (`SYMBLK.block_component_definite_symmetry`). -/
  definiteSublatticeLabels : ∀ (E : ℝ) (c : V → ℝ), c ≠ 0 → ALTPT.orbitalEquation F α β E c →
    ∀ s : Bool, (fun j : {i // F.side i = s} => c j.1) = 0 ∨
      SYMBLK.IsGenEigenpair (SYMBLK.blockSub F.side (evenPart F α β) s)
        (SYMBLK.blockSub F.side (1 : Matrix V V ℝ) s) (fun j => c j.1) ((E - α) ^ 2)
  /-- **Composition product**: `E` is a π orbital energy if and only if `(E − α)²` is an
  eigenvalue of one of the two sublattice blocks of the even part `K²`. -/
  spectrumFromSublattices : ∀ E : ℝ, ALTPT.IsPiEnergy F α β E ↔
    ∃ s : Bool, ∃ cs : {i // F.side i = s} → ℝ,
      SYMBLK.IsGenEigenpair (SYMBLK.blockSub F.side (evenPart F α β) s)
        (SYMBLK.blockSub F.side (1 : Matrix V V ℝ) s) cs ((E - α) ^ 2)

/-- **Main declaration `ChemRelation.Result`.** For every alternant framework `F` (finite
atom type, bipartite bond relation), uniform Hückel parameters `α`, `β` and zero overlap,
and every record `B` of bridge premises — BP1, the basis-change invariance of the
generalized spectrum on the atom index type (the statement of the left endpoint's
`SYMBLK.basis_change_spectrum_invariant`); BP2 and BP3, the symmetric involutive sign
matrix and the reflection identity `Dᵀ H D = 2α • 1 − H` — the left endpoint's theory and
the right endpoint's theory compose as described in `RelationResult`: the pairing theorem
is the basis-change invariance at `T = D`; the even part `K²` is block diagonal, its
secular problem decouples by sublattice with definite labels, and the π energies are
exactly the numbers `α ± √μ` with `μ` running over the eigenvalues of the sublattice blocks
of `K²`. -/
theorem Result (F : ALTPT.AlternantFramework V) (α β : ℝ) (B : BridgePremises F α β) :
    RelationResult F α β where
  pairingEnergy := pairingEnergy_of_bridgePremises F α β B
  piEnergyPairing := piEnergy_pairing F α β
  oddStructure i j h := oddPart_eq_of_same_side F α β h
  huckelBlockDiagonal_iff := huckelBlockDiagonal_iff F α β
  evenCommuting := evenPart_mul_signMatrix F α β
  evenBlockDiagonal := evenPart_blockDiagonal F α β
  overlapBlockDiagonal := one_blockDiagonal F.side
  secularDecouplingEven :=
    SYMBLK.secular_block_decoupling F.side (evenPart_blockDiagonal F α β) (one_blockDiagonal F.side)
  definiteSublatticeLabels E c hc h := definiteSublatticeLabels F α β E hc h
  spectrumFromSublattices := piEnergy_iff_sublatticeBlocks F α β

/-- **Closed form of the main result**: all bridge premises are discharged by the accepted
declarations of the two endpoints (`bridgePremises`). -/
theorem result_closed (F : ALTPT.AlternantFramework V) (α β : ℝ) : RelationResult F α β :=
  Result F α β (bridgePremises F α β)

/-- **The right endpoint's primary statement from the left endpoint's basis-change
invariance** (closed form). -/
theorem rightPairing_of_left : RightPairingStatement V :=
  rightPairingStatement_of_basisChange (basisChangeInvarianceOn V)

end Main

/-! ## Scope of the left endpoint's selection rule -/

section SelectionRule
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the minimal alternant regime (exactly one atom on each sublattice) the even part is
an invariant operator of the alternating action and the left endpoint's selection rule
`SYMBLK.hamiltonian_block_diagonal` yields its block diagonality. -/
theorem selectionRule_minimalRegime (F : ALTPT.AlternantFramework V) (α β : ℝ)
    [Unique (Sublattice F true)] [Unique (Sublattice F false)] :
    SYMBLK.IsBlockDiagonal F.side (evenPart F α β) :=
  evenPart_blockDiagonal_of_selectionRule F α β

/-- **Compatibility boundary for the selection rule.** As soon as a sublattice carries two
distinct atoms, the alternating representation on it is reducible, so the irreducibility
hypothesis of `SYMBLK.hamiltonian_block_diagonal` fails: the selection rule of the left
endpoint does not reach the bipartition grading of a general alternant framework (the
irreducible representations occur with multiplicity `|A|` and `|B|`). -/
theorem selectionRule_not_available (F : ALTPT.AlternantFramework V) (s : Bool)
    (i j : Sublattice F s) (hij : i ≠ j) :
    ¬ Representation.IsIrreducible (altRep F s) :=
  altRep_not_irreducible F s i j hij

end SelectionRule

/-! ## The concrete witness: allyl -/

section Witness

/-- Both sublattices of allyl are nonempty (A = {0, 2}, B = {1}). -/
instance allyl_subA_nonempty : Nonempty (Sublattice ALTPT.allylFramework true) := ⟨⟨0, rfl⟩⟩
instance allyl_subB_nonempty : Nonempty (Sublattice ALTPT.allylFramework false) := ⟨⟨1, rfl⟩⟩

/-- A coefficient vector with a nonzero entry on the sublattice `s` has a nonzero
`s`-component. -/
lemma block_comp_ne_zero (F : ALTPT.AlternantFramework V) (s : Bool) (c : V → ℝ) (k : V)
    (hk : F.side k = s) (hck : c k ≠ 0) : (fun j : Sublattice F s => c j.1) ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨k, hk⟩
  simpa using hck h0

theorem witness_bond : ALTPT.allylFramework.bond 0 1 := by
  simp [ALTPT.allylBond, ALTPT.allylFramework_bond]

/-- **Nonempty concrete witness.** The allyl chain `ALTPT.allylFramework` (a bipartite
three-carbon chain A–B–A) satisfies the full bundled conclusion for all Hückel parameters:
`ChemRelation.Result` holds on it with the bridge premises discharged by the two
endpoints. -/
theorem witness (α β : ℝ) : RelationResult ALTPT.allylFramework α β :=
  result_closed ALTPT.allylFramework α β

/-- The witness lies in the non-degenerate regime: it has a bond, hence for `β ≠ 0` its
Hückel matrix is not block diagonal with respect to the sublattice label. -/
theorem witness_huckel_not_blockDiagonal (α β : ℝ) (hβ : β ≠ 0) :
    ¬ SYMBLK.IsBlockDiagonal ALTPT.allylFramework.side (ALTPT.huckelMatrix ALTPT.allylFramework α β) := by
  intro h
  rw [(witness α β).huckelBlockDiagonal_iff] at h
  rcases h with h | h
  · exact hβ h
  · exact h ⟨0, 1, witness_bond⟩

/-- **The pairing theorem on the witness, through the left endpoint's basis-change
invariance**: the allyl orbital `(1, √2, 1)` at `E = α + √2 β` (the right endpoint's
`ALTPT.allyl_witness_equation`) is paired with its sign reversal at `E' = α − √2 β`. -/
theorem witness_pairing (α β : ℝ) :
    ALTPT.huckelMatrix ALTPT.allylFramework α β *ᵥ
        (ALTPT.signMatrix ALTPT.allylFramework *ᵥ ALTPT.allylWitnessVector) =
      (2 * α - (α + Real.sqrt 2 * β)) •
        (ALTPT.signMatrix ALTPT.allylFramework *ᵥ ALTPT.allylWitnessVector) :=
  ((witness α β).pairingEnergy _ ALTPT.allylWitnessVector).mp (ALTPT.allyl_witness_equation α β)

/-- The explicit orbital `(1, 0, −1)` of allyl at the self-paired energy `α`. -/
theorem allyl_zero_vector_equation (α β : ℝ) :
    ALTPT.orbitalEquation ALTPT.allylFramework α β α ![1, 0, -1] := by
  funext i
  fin_cases i <;>
    simp [ALTPT.huckelMatrix_apply, ALTPT.allylFramework_bond, ALTPT.allylBond, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]

/-- **The sublattice blocks of the witness.** Through the left endpoint's definite-label
theorem, the allyl orbital `(1, √2, 1)` gives a nonzero eigenvector of each sublattice
block of `K²` with eigenvalue `2β²` (the square of `√2 β`, the offset of the paired levels
`α ± √2 β` from the site energy), and the orbital `(1, 0, −1)` gives a nonzero eigenvector
of the block A with eigenvalue `0` (the self-paired level `α`). -/
theorem witness_blockEigenpairs (α β : ℝ) :
    (∃ cs : Sublattice ALTPT.allylFramework true → ℝ, cs ≠ 0 ∧
       SYMBLK.IsGenEigenpair
         (SYMBLK.blockSub ALTPT.allylFramework.side (evenPart ALTPT.allylFramework α β) true)
         (SYMBLK.blockSub ALTPT.allylFramework.side 1 true) cs (2 * β ^ 2)) ∧
    (∃ cs : Sublattice ALTPT.allylFramework false → ℝ, cs ≠ 0 ∧
       SYMBLK.IsGenEigenpair
         (SYMBLK.blockSub ALTPT.allylFramework.side (evenPart ALTPT.allylFramework α β) false)
         (SYMBLK.blockSub ALTPT.allylFramework.side 1 false) cs (2 * β ^ 2)) ∧
    (∃ cs : Sublattice ALTPT.allylFramework true → ℝ, cs ≠ 0 ∧
       SYMBLK.IsGenEigenpair
         (SYMBLK.blockSub ALTPT.allylFramework.side (evenPart ALTPT.allylFramework α β) true)
         (SYMBLK.blockSub ALTPT.allylFramework.side 1 true) cs 0) := by
  have hs : (α + Real.sqrt 2 * β - α) ^ 2 = 2 * β ^ 2 := by
    calc (α + Real.sqrt 2 * β - α) ^ 2 = (Real.sqrt 2) ^ 2 * β ^ 2 := by ring
      _ = 2 * β ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rcases (witness α β).definiteSublatticeLabels _ ALTPT.allylWitnessVector
      ALTPT.allyl_witness_nontrivial (ALTPT.allyl_witness_equation α β) true with h | h
    · exact ((block_comp_ne_zero ALTPT.allylFramework true ALTPT.allylWitnessVector 0 rfl
        (by simp)) h).elim
    · exact ⟨_, block_comp_ne_zero ALTPT.allylFramework true ALTPT.allylWitnessVector 0 rfl
        (by simp), by rw [hs] at h; exact h⟩
  · rcases (witness α β).definiteSublatticeLabels _ ALTPT.allylWitnessVector
      ALTPT.allyl_witness_nontrivial (ALTPT.allyl_witness_equation α β) false with h | h
    · exact ((block_comp_ne_zero ALTPT.allylFramework false ALTPT.allylWitnessVector 1 rfl
        (by rw [ALTPT.allylWitnessVector_one]; exact hsq2)) h).elim
    · exact ⟨_, block_comp_ne_zero ALTPT.allylFramework false ALTPT.allylWitnessVector 1 rfl
        (by rw [ALTPT.allylWitnessVector_one]; exact hsq2), by rw [hs] at h; exact h⟩
  · rcases (witness α β).definiteSublatticeLabels _ ![1, 0, -1] (by simp)
      (allyl_zero_vector_equation α β) true with h | h
    · exact ((block_comp_ne_zero ALTPT.allylFramework true ![1, 0, -1] 2 rfl
        (by simp)) h).elim
    · rw [show (α - α) ^ 2 = 0 from by ring] at h
      exact ⟨_, block_comp_ne_zero ALTPT.allylFramework true ![1, 0, -1] 2 rfl (by simp), h⟩

/-- **The composition at work on the witness.** The block eigenpair of eigenvalue `2β²`
certifies, through `spectrumFromSublattices` (block decoupling of the left endpoint composed
with the pairing theorem of the right endpoint), that the paired level `α + √2 β` is a π
orbital energy; the block eigenpair of eigenvalue `0` certifies the self-paired level `α`. -/
theorem witness_pairedLevel (α β : ℝ) :
    ALTPT.IsPiEnergy ALTPT.allylFramework α β (α + Real.sqrt 2 * β) := by
  obtain ⟨cs, hne, h⟩ := (witness_blockEigenpairs α β).1
  refine ((witness α β).spectrumFromSublattices _).mpr ⟨true, cs, ?_⟩
  rw [show (α + Real.sqrt 2 * β - α) ^ 2 = 2 * β ^ 2 by
    calc (α + Real.sqrt 2 * β - α) ^ 2 = (Real.sqrt 2) ^ 2 * β ^ 2 := by ring
      _ = 2 * β ^ 2 := by rw [Real.sq_sqrt (by norm_num)]]
  exact h

theorem witness_selfPairedLevel (α β : ℝ) : ALTPT.IsPiEnergy ALTPT.allylFramework α β α := by
  obtain ⟨cs, hne, h⟩ := (witness_blockEigenpairs α β).2.2
  refine ((witness α β).spectrumFromSublattices α).mpr ⟨true, cs, ?_⟩
  rw [show (α - α) ^ 2 = 0 from by ring]
  exact h

/-- The reflection of the witness level is a π energy as well, and the two levels differ
when `β ≠ 0`. -/
theorem witness_reflectedLevel (α β : ℝ) :
    ALTPT.IsPiEnergy ALTPT.allylFramework α β (2 * α - (α + Real.sqrt 2 * β)) :=
  ((witness α β).piEnergyPairing _).mp (witness_pairedLevel α β)

theorem witness_pairedLevels_ne (α β : ℝ) (hβ : β ≠ 0) :
    (α + Real.sqrt 2 * β : ℝ) ≠ 2 * α - (α + Real.sqrt 2 * β) := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  intro h
  apply hs
  rcases mul_eq_zero.mp (show Real.sqrt 2 * β = 0 by linarith) with h' | h'
  · exact h'
  · exact absurd h' hβ

/-- **The selection rule is not available on the witness**: the sublattice A = {0, 2} of
allyl carries two atoms, so the alternating representation on A is reducible and the
irreducibility hypothesis of the left endpoint's `SYMBLK.hamiltonian_block_diagonal`
fails. The block structure of the even part on allyl comes from the commuting with the
sign matrix (`evenPart_blockDiagonal`), not from the selection rule. -/
theorem witness_selectionRule_not_available :
    ¬ Representation.IsIrreducible (altRep ALTPT.allylFramework true) :=
  selectionRule_not_available ALTPT.allylFramework true ⟨0, rfl⟩ ⟨2, rfl⟩ (by decide)

end Witness

/-! ## Minimal regime in which the selection rule does apply: ethylene -/

section Minimal

/-- The two-atom single-bond framework (ethylene): the minimal alternant system, with one
atom on each sublattice. -/
def ethyleneFramework : ALTPT.AlternantFramework (Fin 2) where
  side := ![true, false]
  bond i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  bondDecidable := by
    intro i j
    infer_instance
  bond_symm := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  bond_cross := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

instance ethylene_subA_unique : Unique (Sublattice ethyleneFramework true) where
  default := ⟨0, rfl⟩
  uniq a := by
    have := a.2
    fin_cases a
    rfl

instance ethylene_subB_unique : Unique (Sublattice ethyleneFramework false) where
  default := ⟨1, rfl⟩
  uniq a := by
    have := a.2
    fin_cases a
    rfl

/-- In the minimal regime the hypotheses of the left endpoint's selection rule are
satisfied by the alternating action, and it yields the block diagonality of the even part:
the selection-rule route is not vacuous. -/
theorem ethylene_selectionRule (α β : ℝ) :
    SYMBLK.IsBlockDiagonal ethyleneFramework.side (evenPart ethyleneFramework α β) :=
  selectionRule_minimalRegime ethyleneFramework α β

/-- The minimal system also lies in the non-degenerate regime: with `β ≠ 0` its Hückel
matrix is not block diagonal. -/
theorem ethylene_huckel_not_blockDiagonal (α β : ℝ) (hβ : β ≠ 0) :
    ¬ SYMBLK.IsBlockDiagonal ethyleneFramework.side
        (ALTPT.huckelMatrix ethyleneFramework α β) := by
  intro h
  rw [(result_closed ethyleneFramework α β).huckelBlockDiagonal_iff] at h
  rcases h with h | h
  · exact hβ h
  · exact h ⟨0, 1, by simp [ethyleneFramework]⟩

/-- The minimal system satisfies the full bundled conclusion. -/
theorem ethylene_witness (α β : ℝ) : RelationResult ethyleneFramework α β :=
  result_closed ethyleneFramework α β

end Minimal

/-! ## Exclusion point: the non-bipartite ring -/

section Exclusion

/-- **Exclusion point.** The cyclopropenyl ring (three-membered cycle) has no bond sign:
there is no sign assignment `d` with `d_r² = 1` and `d_i d_j = −1` on every bond. Hence
its Hückel matrix has no odd part with respect to any bipartition, the bridge premises of
the relation cannot be set up, and the pairing fails (`E = 2` is a secular root at
`α = 0, β = 1` while `E = −2` is not). -/
theorem cyclopropenyl_no_bond_sign :
    ¬ ∃ d : Fin 3 → ℝ, (∀ i, d i * d i = 1) ∧
      ∀ ⦃i j : Fin 3⦄, ALTPT.cyclopropenylBond i j → d i * d j = -1 := by
  rintro ⟨d, hd, hdd⟩
  apply ALTPT.cyclopropenyl_not_bipartite
  refine ⟨fun i => decide (0 < d i), fun i j hb hij => ?_⟩
  have h := hdd hb
  have hne : ∀ k : Fin 3, d k ≠ 0 := by
    intro k h0
    have hk := hd k
    rw [h0] at hk
    norm_num at hk
  change decide (0 < d i) = decide (0 < d j) at hij
  rw [decide_eq_decide] at hij
  by_cases hi : 0 < d i
  · have hj := hij.mp hi
    have hpos := mul_pos hi hj
    linarith
  · have hj : ¬ 0 < d j := fun hj => hi (hij.mpr hj)
    have hi' : d i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (fun heq => hne i heq)
    have hj' : d j < 0 := lt_of_le_of_ne (le_of_not_gt hj) (fun heq => hne j heq)
    have hpos := mul_pos (neg_pos_of_neg hi') (neg_pos_of_neg hj')
    linarith

/-- The exclusion point together with the right endpoint's own scope check: no bipartition,
no bond sign, and the pairing conclusion fails. -/
theorem exclusion_point :
    (¬ ∃ side : Fin 3 → Bool, ∀ i j : Fin 3, ALTPT.cyclopropenylBond i j → side i ≠ side j) ∧
    ¬ (∃ d : Fin 3 → ℝ, (∀ i, d i * d i = 1) ∧
      ∀ ⦃i j : Fin 3⦄, ALTPT.cyclopropenylBond i j → d i * d j = -1) ∧
    (ALTPT.IsSecularRoot (ALTPT.cyclopropenylHamiltonian 0 1) (0 + 2 * 1) ∧
      ¬ ALTPT.IsSecularRoot (ALTPT.cyclopropenylHamiltonian 0 1) (0 - 2 * 1)) :=
  ⟨ALTPT.cyclopropenyl_not_bipartite, cyclopropenyl_no_bond_sign,
    ALTPT.alternant_pairing_fails_outside_scope⟩

end Exclusion

end ChemRelation
