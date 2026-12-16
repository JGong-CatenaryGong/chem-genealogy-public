/-
Relation statements for the Slater–Condon ↔ hydrogenic-spectrum study
(TH-000061 vs TH-000174).

The candidate space and bridge premises are recorded in `report.json`.  At the
Lean level every statement about the composition is quantified over a
`HydrogenicShellEmbedding`, whose fields are the explicit bridge hypotheses:
on a finite spin-orbital shell of cardinality `HEN.degeneracyWithSpin n`, the
SCOND one-body matrix is `E_n I` and the two-electron tensor is zero.

Main results:

* `shell_card`, `spinFreeShell_card`, `singleton_count` — cardinality of the
  shell spin-orbitals is `2 n²`, of the spin-free orbital labels is `n²`, and
  there are exactly `2 n²` distinct singleton determinants;
* `singleton_diag` — the SCOND diagonal rule reduces to `E_n` for every
  singleton determinant;
* `singleton_offdiag` / `one_electron_block` — all singleton determinants are
  mutually uncoupled, so the one-electron SCOND block is the scalar `E_n I`;
* `singleton_negative` — under the hydrogenic positivity hypotheses the
  singleton energy `E_n` is negative;
* `pair_sector_not_single_level` — a two-electron SCOND determinant with a
  nonzero antisymmetrised pair integral does not reproduce a single hydrogenic
  level, excluding an unrestricted many-electron identification;
* `witness` — a closed concrete instance at `μ = mₑ = Z = E_R = 1`, `n = 1`.
-/
import Definitions

namespace ChemRelation

open Finset

noncomputable section

/-! ### Cardinality of the hydrogenic shell -/

/-- The spin-orbital shell of level `E.n` has `2 E.n²` elements by
`HEN.spin_degeneracy_eq`. -/
theorem shell_card (E : HydrogenicShellEmbedding) :
    Fintype.card (ShellIndex E.n) = 2 * E.n ^ 2 := by
  change Fintype.card (Fin (HEN.degeneracyWithSpin E.n)) = 2 * E.n ^ 2
  rw [Fintype.card_fin]
  exact HEN.spin_degeneracy_eq E.n

/-- The spin-free orbital label set of level `n` has `n²` elements by
`HEN.degeneracy_eq`. -/
theorem spinFreeShell_card (n : ℕ) :
    Fintype.card (Fin (HEN.degeneracy n)) = n ^ 2 := by
  rw [Fintype.card_fin]
  exact HEN.degeneracy_eq n

/-- The singleton determinants of the hydrogenic shell are in bijection with
its spin-orbitals, so their number is `2 n²`. -/
theorem singleton_count (n : ℕ) :
    (Finset.univ.image (fun p : ShellIndex n => singletonDet p)).card =
      2 * n ^ 2 := by
  have hinj : Function.Injective (fun p : ShellIndex n => singletonDet p) := by
    intro p q hpq
    have hpq' : singletonDet p = singletonDet q := hpq
    have hmem : p ∈ singletonDet q := by
      rw [← hpq']
      simp [singletonDet]
    simpa [singletonDet] using hmem
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [show Fintype.card (ShellIndex n) = HEN.degeneracyWithSpin n by
    simp [ShellIndex]]
  exact HEN.spin_degeneracy_eq n

/-! ### The one-electron block from the Slater–Condon rules -/

/-- **SCOND diagonal rule on a singleton.**  For every `p`, the diagonal
matrix element of a hydrogenic-shell embedding is `E_n`. -/
theorem singleton_diag (E : HydrogenicShellEmbedding) (p : ShellIndex E.n) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet p) =
      HEN.levelEnergy E.mu E.me E.Z E.ER E.n := by
  rw [SCOND.me_diag E.h E.w (singletonDet p) E.h_herm E.w_pair]
  have hzero : (∑ i ∈ singletonDet p,
      ∑ j ∈ (singletonDet p).filter (fun j => i < j),
        SCOND.wbar E.w i j i j) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hip : i = p := by simpa [singletonDet] using hi
    subst hip
    refine Finset.sum_eq_zero ?_
    intro j hj
    simp [singletonDet] at hj
    rcases hj with ⟨rfl, hlt⟩
    exact absurd hlt (lt_irrefl _)
  simp only [singletonDet, Finset.sum_singleton] at hzero ⊢
  rw [hzero, add_zero, E.h_diag]

/-- **SCOND one-substitution rule between distinct singleton determinants.**
If `p ≠ q`, the matrix element between the two one-electron determinants
vanishes because the embedding's one-body matrix is diagonal. -/
theorem singleton_offdiag (E : HydrogenicShellEmbedding) {p q : ShellIndex E.n}
    (hpq : p ≠ q) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet q) = 0 := by
  have hp_mem : p ∈ singletonDet p := by simp [singletonDet]
  have hq_not : q ∉ singletonDet p := by simp [singletonDet, hpq.symm]
  have hone := SCOND.me_oneSubst (h := E.h) (w := E.w)
    (p := p) (q := q) (S := singletonDet p) hp_mem hq_not E.h_herm E.w_pair
  have hspec : SCOND.exc1 (singletonDet p) p q =
      some (insert q ((singletonDet p).erase p),
        SCOND.exc1Phase (singletonDet p) p q) :=
    SCOND.exc1_spec hp_mem hq_not
  rw [hspec] at hone
  have hqset : insert q ((singletonDet p).erase p) = singletonDet q := by
    simp [singletonDet]
  rw [hqset] at hone
  simp only [SCOND.mePhased] at hone
  simp [singletonDet, E.h_offdiag p q hpq] at hone
  have hphase : SCOND.exc1Phase (singletonDet p) p q ≠ 0 := by
    unfold SCOND.exc1Phase
    exact pow_ne_zero _ (by norm_num)
  exact hone.resolve_left hphase

/-- The diagonal singleton rule specialized to the canonical `shellH`/`shellW`
model (avoids any dependent-type unfolding of `canonicalEmbedding`). -/
theorem shellH_diag (mu me Z ER : ℝ) (n : ℕ) (p : ShellIndex n) :
    SCOND.me (shellH mu me Z ER n) (shellW n)
      (singletonDet p) (singletonDet p) = HEN.levelEnergy mu me Z ER n := by
  rw [SCOND.me_diag _ _ _ (shellH_herm mu me Z ER n) (shellW_pair n)]
  have hzero : (∑ i ∈ singletonDet p,
      ∑ j ∈ (singletonDet p).filter (fun j => i < j),
        SCOND.wbar (shellW n) i j i j) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hip : i = p := by simpa [singletonDet] using hi
    subst hip
    refine Finset.sum_eq_zero ?_
    intro j hj
    simp [singletonDet] at hj
    rcases hj with ⟨rfl, hlt⟩
    exact absurd hlt (lt_irrefl _)
  simp only [singletonDet, Finset.sum_singleton] at hzero ⊢
  rw [hzero, add_zero]
  simp [shellH]

/-- The off-diagonal singleton vanishing specialized to the canonical
`shellH`/`shellW` model. -/
theorem shellH_offdiag (mu me Z ER : ℝ) (n : ℕ) {p q : ShellIndex n}
    (hpq : p ≠ q) :
    SCOND.me (shellH mu me Z ER n) (shellW n)
      (singletonDet p) (singletonDet q) = 0 := by
  have hp_mem : p ∈ singletonDet p := by simp [singletonDet]
  have hq_not : q ∉ singletonDet p := by simp [singletonDet, hpq.symm]
  have hone := SCOND.me_oneSubst (h := shellH mu me Z ER n) (w := shellW n)
    (p := p) (q := q) (S := singletonDet p) hp_mem hq_not
    (shellH_herm mu me Z ER n) (shellW_pair n)
  have hspec : SCOND.exc1 (singletonDet p) p q =
      some (insert q ((singletonDet p).erase p),
        SCOND.exc1Phase (singletonDet p) p q) :=
    SCOND.exc1_spec hp_mem hq_not
  rw [hspec] at hone
  have hqset : insert q ((singletonDet p).erase p) = singletonDet q := by
    simp [singletonDet]
  rw [hqset] at hone
  simp only [SCOND.mePhased] at hone
  simp [singletonDet, shellH, hpq] at hone
  have hphase : SCOND.exc1Phase (singletonDet p) p q ≠ 0 := by
    unfold SCOND.exc1Phase
    exact pow_ne_zero _ (by norm_num)
  exact hone.resolve_left hphase

/-- **Scalar one-electron block.**  On singleton determinants the SCOND
Hamiltonian matrix is exactly `E_n I`: diagonal value `E_n`, off-diagonal
value zero. -/
theorem one_electron_block (E : HydrogenicShellEmbedding) (p q : ShellIndex E.n) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet q) =
      if p = q then HEN.levelEnergy E.mu E.me E.Z E.ER E.n else 0 := by
  by_cases hpq : p = q
  · subst q
    simp [singleton_diag]
  · simp [hpq, singleton_offdiag E hpq]

/-- Under the hydrogenic positivity assumptions, every singleton diagonal
matrix element is the negative bound-state energy `E_n < 0`. -/
theorem singleton_negative (E : HydrogenicShellEmbedding)
    (hmu : 0 < E.mu) (hme : 0 < E.me) (hZ : E.Z ≠ 0) (hER : 0 < E.ER)
    (hn : 0 < E.n) (p : ShellIndex E.n) :
    SCOND.me E.h E.w (singletonDet p) (singletonDet p) < 0 := by
  rw [singleton_diag]
  exact HEN.levelEnergy_neg hmu hme hZ hER hn

/-! ### Boundary: the two-electron sector is not a single hydrogenic level -/

/-- Diagonal one-body matrix on `Fin 2` with value `-1`. -/
def pairH2 : Fin 2 → Fin 2 → ℝ :=
  fun p q => if p = q then (-1 : ℝ) else 0

/-- Symmetric two-electron tensor supported on the pair `(0,1)` and its
pair-swap partner `(1,0)`, with value `2`. -/
def pairW2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun p q r s =>
    if (p = 0 ∧ q = 1 ∧ r = 0 ∧ s = 1) ∨
        (p = 1 ∧ q = 0 ∧ r = 1 ∧ s = 0) then 2 else 0

lemma pairH2_herm : ∀ p q : Fin 2, pairH2 p q = pairH2 q p := by
  intro p q
  fin_cases p <;> fin_cases q <;> norm_num [pairH2]

lemma pairW2_pair : ∀ p q r s : Fin 2,
    pairW2 p q r s = pairW2 q p s r := by
  intro p q r s
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    norm_num [pairW2]

/-- **Exclusion point for the two-electron sector.**  With a nonzero
antisymmetrised pair integral, the Slater–Condon diagonal value for the
two-electron determinant is `0`, whereas the single hydrogenic level `E_1` for
the same numerical parameters is `-1`.  Hence the one-electron identification
cannot be extended to interacting many-electron determinants. -/
theorem pair_sector_not_single_level :
    SCOND.me pairH2 pairW2 ({0, 1} : Finset (Fin 2)) {0, 1} = 0 ∧
      HEN.levelEnergy 1 1 1 1 1 = -1 := by
  constructor
  · rw [SCOND.me_diag pairH2 pairW2 ({0, 1} : Finset (Fin 2))
      pairH2_herm pairW2_pair]
    norm_num [pairH2, pairW2, SCOND.wbar]
  · unfold HEN.levelEnergy
    norm_num

/-! ### Concrete witness -/

/-- Concrete lowest spin-orbital label of the `n = 1` shell. -/
def witness0 : ShellIndex 1 := ⟨0, by decide⟩

/-- Concrete second spin-orbital label of the `n = 1` shell. -/
def witness1 : ShellIndex 1 := ⟨1, by decide⟩

lemma witness0_ne_witness1 : witness0 ≠ witness1 := by
  intro h
  have hv := congrArg Fin.val h
  norm_num [witness0, witness1] at hv

lemma witness_level_value : HEN.levelEnergy 1 1 1 1 1 = -1 := by
  unfold HEN.levelEnergy
  norm_num

/-- **Concrete witness.**  At `μ = mₑ = Z = E_R = 1` and `n = 1` the
hydrogenic level is `-1`, the shell contains two spin-orbitals, and the
singleton determinant with the concrete lowest label has SCOND diagonal value
`-1`; the distinct singleton has zero coupling to it. -/
theorem witness :
    HEN.levelEnergy 1 1 1 1 1 = -1 ∧
      Fintype.card (ShellIndex 1) = 2 ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1)
        (singletonDet witness0) (singletonDet witness0) = -1 ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1)
        (singletonDet witness0) (singletonDet witness1) = 0 := by
  have hdiag := shellH_diag 1 1 1 1 1 witness0
  have hoff := shellH_offdiag 1 1 1 1 1 witness0_ne_witness1
  rw [witness_level_value] at hdiag
  refine ⟨witness_level_value, ?_, ?_, ?_⟩
  · change Fintype.card (Fin (HEN.degeneracyWithSpin 1)) = 2
    rw [Fintype.card_fin]
    decide
  · exact hdiag
  · exact hoff

/-! ### The full relation claim -/

/-- The bundled relation content proved in this artifact. -/
structure Claim : Prop where
  /-- The hydrogenic shell has `2 n²` spin-orbital labels. -/
  shell_cardinality : ∀ (E : HydrogenicShellEmbedding),
    Fintype.card (ShellIndex E.n) = 2 * E.n ^ 2
  /-- The spin-free orbital count is `n²`. -/
  spin_free_cardinality : ∀ n : ℕ, Fintype.card (Fin (HEN.degeneracy n)) = n ^ 2
  /-- There are exactly `2 n²` distinct singleton determinants. -/
  singleton_determinant_count : ∀ n : ℕ,
    (Finset.univ.image (fun p : ShellIndex n => singletonDet p)).card = 2 * n ^ 2
  /-- The SCOND diagonal rule on any singleton is the hydrogenic level `E_n`. -/
  diagonal_composition : ∀ (E : HydrogenicShellEmbedding) (p : ShellIndex E.n),
    SCOND.me E.h E.w (singletonDet p) (singletonDet p) =
      HEN.levelEnergy E.mu E.me E.Z E.ER E.n
  /-- Distinct singleton determinants have zero SCOND matrix element. -/
  off_diagonal_vanishes : ∀ (E : HydrogenicShellEmbedding) {p q : ShellIndex E.n},
    p ≠ q → SCOND.me E.h E.w (singletonDet p) (singletonDet q) = 0
  /-- The whole one-electron block is `E_n I`. -/
  one_electron_block_scalar : ∀ (E : HydrogenicShellEmbedding) (p q : ShellIndex E.n),
    SCOND.me E.h E.w (singletonDet p) (singletonDet q) =
      if p = q then HEN.levelEnergy E.mu E.me E.Z E.ER E.n else 0
  /-- Under the hydrogenic positivity hypotheses singleton energies are negative. -/
  negative_levels : ∀ (E : HydrogenicShellEmbedding),
    0 < E.mu → 0 < E.me → E.Z ≠ 0 → 0 < E.ER → 0 < E.n →
      ∀ p : ShellIndex E.n,
        SCOND.me E.h E.w (singletonDet p) (singletonDet p) < 0
  /-- The interacting two-electron sector is not a single hydrogenic level. -/
  many_electron_boundary :
    SCOND.me pairH2 pairW2 ({0, 1} : Finset (Fin 2)) {0, 1} = 0 ∧
      HEN.levelEnergy 1 1 1 1 1 = -1
  /-- Concrete non-vacuity witness. -/
  witness_level : HEN.levelEnergy 1 1 1 1 1 = -1
  witness_card : Fintype.card (ShellIndex 1) = 2
  witness_singletons :
    ∃ p q : ShellIndex 1, p ≠ q ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1) (singletonDet p) (singletonDet p) = -1 ∧
      SCOND.me (shellH 1 1 1 1 1) (shellW 1) (singletonDet p) (singletonDet q) = 0

/-- **Main declaration.**  The formal relation between TH-000061
(Slater–Condon Rules) and TH-000174 (hydrogenic Coulomb spectrum): a
conditional composition on the one-electron single-determinant sector. -/
theorem Result : Claim where
  shell_cardinality := shell_card
  spin_free_cardinality := spinFreeShell_card
  singleton_determinant_count := singleton_count
  diagonal_composition := singleton_diag
  off_diagonal_vanishes := fun E _ _ hpq => singleton_offdiag E hpq
  one_electron_block_scalar := one_electron_block
  negative_levels := singleton_negative
  many_electron_boundary := pair_sector_not_single_level
  witness_level := witness.1
  witness_card := witness.2.1
  witness_singletons := by
    refine ⟨witness0, witness1, witness0_ne_witness1, ?_, ?_⟩
    · have h := shellH_diag 1 1 1 1 1 witness0
      rw [witness_level_value] at h
      exact h
    · exact shellH_offdiag 1 1 1 1 1 witness0_ne_witness1

end

end ChemRelation