import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Candidate space and bridge definitions (TH-000008 ↔ TH-000061)

The left theory (Landau–Zener) is a one-parameter family of survival
probabilities indexed by a constant coupling `V`, a sweep slope `α ≠ 0` and a
positive reduced Planck constant `ℏ`.  The right theory (Slater–Condon) is a
matrix-element calculus for a second-quantized many-electron Hamiltonian,
indexed by one- and two-electron integrals over an orthonormal spin-orbital set.

The only interface-level quantity that can be matched without adding new
physics is the off-diagonal coupling of a two-determinant subspace: the
Slater–Condon one-substitution rule supplies a real matrix element between the
reference determinant `{0}` and the singly substituted determinant `{1}`.  The
candidate bridge below identifies that matrix element with the Landau–Zener
constant coupling `V`.  It is deliberately kept as a hypothesis: neither card
states it, and it does not supply the Landau–Zener sweep slope `α` or `ℏ`.
-/

namespace ChemRelation

open Finset

/-- The minimal two-determinant reduction of the Slater–Condon interface.

`h` is the one-electron integral matrix and `w` the two-electron integral
tensor, together with the Hermiticity and pair-swap hypotheses used by the
accepted Slater–Condon theorems. -/
structure SCONDTwoLevel where
  h : Fin 2 → Fin 2 → ℝ
  w : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ
  hh : ∀ a b, h a b = h b a
  hw : ∀ a b c d, w a b c d = w b a d c

/-- The off-diagonal coupling supplied by the Slater–Condon one-substitution
rule, for the reference determinant `{0}` and the substitution `0 → 1`. -/
noncomputable def SCONDTwoLevel.coupling (R : SCONDTwoLevel) : ℝ :=
  SCOND.mePhased R.h R.w ({0} : Finset (Fin 2))
    (SCOND.exc1 ({0} : Finset (Fin 2)) 0 1)

/-- Candidate bridge: the Landau–Zener constant coupling equals the
Slater–Condon one-substitution matrix element.  This is the only bridge
considered; it is a hypothesis, not a theorem of either accepted artifact. -/
def Bridge (M : LZ.LandauZenerModel) (R : SCONDTwoLevel) : Prop :=
  M.V = R.coupling

/-- Concrete one-electron integrals: `h 0 1 = h 1 0 = 1`, all others zero. -/
def hWitness : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0

/-- No two-electron interaction in the concrete witness. -/
def wWitness : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ => 0

lemma hWitness_symm : ∀ a b, hWitness a b = hWitness b a := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hWitness]

lemma wWitness_symm : ∀ a b c d, wWitness a b c d = wWitness b a d c := by
  intro a b c d
  rfl

/-- The concrete two-determinant Slater–Condon data used as a witness. -/
def witnessData : SCONDTwoLevel where
  h := hWitness
  w := wWitness
  hh := hWitness_symm
  hw := wWitness_symm

end ChemRelation
