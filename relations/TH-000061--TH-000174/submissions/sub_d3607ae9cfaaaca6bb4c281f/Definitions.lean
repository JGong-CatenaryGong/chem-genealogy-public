/-
Bridge layer for the Slater–Condon ↔ hydrogenic-spectrum relation study
(TH-000061 vs TH-000174).

The accepted interfaces are imported read-only (`Proofs.LeftInterface`,
`Proofs.RightInterface`); no declaration of either side is modified here.

The bridge vocabulary is deliberately small and algebraic.  It isolates the
one-electron, single-determinant sector shared by the two formalizations:

* `ShellIndex n` — a linearly ordered finite set of `HEN.degeneracyWithSpin n`
  spin-orbital labels;
* `shellH` — the diagonal one-body integral matrix with every diagonal entry
  equal to `HEN.levelEnergy mu me Z ER n` and zero off-diagonal entries;
* `shellW` — the identically zero two-electron tensor (non-interacting
  one-electron model);
* `HydrogenicShellEmbedding` — the explicit bridge hypothesis: a SCOND model on
  the shell whose one-body matrix is the scalar `E_n I` and whose two-electron
  tensor vanishes;
* `canonicalEmbedding` — a concrete witness that the bridge structure is
  inhabited.

This is a conditional composition, not a derivation of hydrogenic quantum
mechanics from Slater–Condon rules or conversely.  See `report.json`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- The finite spin-orbital label set for the hydrogenic shell `n`, with
cardinality taken from the right theory's `HEN.degeneracyWithSpin n`. -/
abbrev ShellIndex (n : ℕ) := Fin (HEN.degeneracyWithSpin n)

/-- The zero two-electron tensor on the hydrogenic shell. -/
def shellW (n : ℕ) :
    ShellIndex n → ShellIndex n → ShellIndex n → ShellIndex n → ℝ :=
  fun _ _ _ _ => 0

/-- The one-body matrix of the non-interacting hydrogenic shell:
`E_n` on every diagonal entry and `0` off diagonal, where
`E_n = HEN.levelEnergy mu me Z ER n`. -/
noncomputable def shellH (mu me Z ER : ℝ) (n : ℕ) :
    ShellIndex n → ShellIndex n → ℝ :=
  fun p q => if p = q then HEN.levelEnergy mu me Z ER n else 0

/-- The canonical `shellH` is symmetric. -/
lemma shellH_herm (mu me Z ER : ℝ) (n : ℕ) :
    ∀ p q : ShellIndex n, shellH mu me Z ER n p q = shellH mu me Z ER n q p := by
  intro p q
  unfold shellH
  by_cases hpq : p = q
  · subst q
    simp
  · have hqp : q ≠ p := fun h => hpq h.symm
    simp [hpq, hqp]

/-- The canonical `shellW` satisfies the pair-swap symmetry. -/
lemma shellW_pair (n : ℕ) :
    ∀ p q r s : ShellIndex n, shellW n p q r s = shellW n q p s r := by
  intro p q r s
  rfl

/-- Explicit bridge hypothesis: a SCOND Hamiltonian on the hydrogenic shell
`Fin (HEN.degeneracyWithSpin n)` whose one-body integral matrix is the scalar
`E_n I` and whose two-electron tensor vanishes.  The fields `h_herm` and
`w_pair` are the two symmetry hypotheses required by `SCOND.slater_condon`;
`h_diag`, `h_offdiag` and `w_zero` are the bridge identification itself. -/
structure HydrogenicShellEmbedding where
  mu : ℝ
  me : ℝ
  Z : ℝ
  ER : ℝ
  n : ℕ
  h : ShellIndex n → ShellIndex n → ℝ
  w : ShellIndex n → ShellIndex n → ShellIndex n → ShellIndex n → ℝ
  h_herm : ∀ p q, h p q = h q p
  w_pair : ∀ p q r s, w p q r s = w q p s r
  h_diag : ∀ p, h p p = HEN.levelEnergy mu me Z ER n
  h_offdiag : ∀ p q, p ≠ q → h p q = 0
  w_zero : ∀ p q r s, w p q r s = 0

/-- The canonical bridge model built from `shellH` and `shellW`. -/
noncomputable def canonicalEmbedding (mu me Z ER : ℝ) (n : ℕ) :
    HydrogenicShellEmbedding where
  mu := mu
  me := me
  Z := Z
  ER := ER
  n := n
  h := shellH mu me Z ER n
  w := shellW n
  h_herm := shellH_herm mu me Z ER n
  w_pair := shellW_pair n
  h_diag := by
    intro p
    simp [shellH]
  h_offdiag := by
    intro p q hpq
    simp [shellH, hpq]
  w_zero := by
    intro p q r s
    rfl

/-- The one-electron determinant with orbital `p` occupied. -/
def singletonDet {n : ℕ} (p : ShellIndex n) : Finset (ShellIndex n) :=
  {p}

end

end ChemRelation