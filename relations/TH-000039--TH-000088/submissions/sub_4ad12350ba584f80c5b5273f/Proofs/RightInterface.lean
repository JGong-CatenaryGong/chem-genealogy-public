/-
  Source-annotated interface copy — Theory TH-000088 (Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule).
  theory_no: TH-000088
  version: 3
  submission_id: sub_292b4459d0e79bd249270a80
  repo_path: theories/TH-000088/v3/submissions/sub_292b4459d0e79bd249270a80
  repo_commit: 2caeb7e3a17581b331298d0f12d81c49230eae59

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs.lean`, `Statements.lean` (declaration names, signatures, definition bodies and proof texts
  preserved).  Only the module-level `import` lines were lifted to the top of this
  file, the artifact-local imports were dropped, and each source module is wrapped
  in a named `section` so that its top-level `variable` and `open` commands keep the
  scope they had in the accepted file.  No declaration is altered.
  Accepted modules not copied (no declarations): none.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp


section Definitions
/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule: definitions

A finite orthonormal eigenbasis `Fin N` with energies `E : Fin N → ℝ` and position
matrix elements `x : Fin N → Fin N → ℝ`.  The oscillator strength of the
transition `n → k` is

`f k n = 2 mₑ (E k - E n) |x k n|² / ℏ²`,

and the Thomas–Reiche–Kuhn rule says that summing over every final state `k`
(including those below `n`) gives one, provided the double commutator
`⟨n|[x,[H,x]]|n⟩` takes its canonical value `ℏ²/mₑ`.
-/

namespace TRK

variable {N : ℕ}

/-- Sum-rule kernel: `∑ₖ (E k - E n) |x k n|²`, half of the diagonal double
commutator. -/
noncomputable def dipoleWeight (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N) : ℝ :=
  ∑ k, (E k - E n) * (x k n) ^ 2

/-- Diagonal matrix element `⟨n|[x,[H,x]]|n⟩ = 2 ∑ₖ (E k - E n)|x k n|²` of the
double commutator, in the energy eigenbasis. -/
noncomputable def doubleCommutatorDiag (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : ℝ :=
  2 * dipoleWeight E x n

/-- Oscillator strength `f k n = 2 mₑ (E k - E n)|x k n|²/ℏ²` of the transition
`n → k`; `ℏ²` is passed as `hbarSq`. -/
noncomputable def oscillatorStrength (me hbarSq : ℝ) (E : Fin N → ℝ)
    (x : Fin N → Fin N → ℝ) (k n : Fin N) : ℝ :=
  2 * me * ((E k - E n) * (x k n) ^ 2) / hbarSq

/-- Total oscillator strength out of the state `n`, summed over every final state. -/
noncomputable def trkSum (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : ℝ :=
  ∑ k, oscillatorStrength me hbarSq E x k n

/-- The canonical-commutator input: the diagonal double commutator equals
`ℏ²/mₑ`, as follows from `[x̂, p̂] = iℏ` for `H = p̂²/(2mₑ) + V(x̂)`. -/
def CanonicalCommutator (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : Prop :=
  doubleCommutatorDiag E x n = hbarSq / me

/-- The position matrix is symmetric (real hermitian matrix elements). -/
def HermitianElements (x : Fin N → Fin N → ℝ) : Prop :=
  ∀ k n, x n k = x k n

end TRK
end Definitions

section Proofs
/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule: proofs

Chain of the argument:

* `double_commutator_diag_eq` evaluates `⟨n|[x,[H,x]]|n⟩` from the commutator
  matrix elements `[H,x] k n = (E k - E n) x k n` and hermiticity, giving
  `2 ∑ₖ (E k - E n)|x k n|²`;
* `trkSum_eq` writes the summed oscillator strength as
  `2 mₑ ∑ₖ (E k - E n)|x k n|² / ℏ²`;
* `trk_sum_rule` combines the two with the canonical value `ℏ²/mₑ` to get
  `∑ₖ f k n = 1`;
* `trk_total_independent` and `trk_isotropic_3d` sum the identity over `N`
  independent electrons and over three isotropic Cartesian directions.
-/

namespace TRK

/-- The diagonal double commutator, written out from the commutator entries
`[H,x] k n = (E k - E n) x k n`, equals twice the sum-rule kernel. -/
theorem double_commutator_diag_eq (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hx : HermitianElements x) :
    (∑ k, (x n k * ((E k - E n) * x k n) - ((E n - E k) * x n k) * x k n))
      = 2 * dipoleWeight E x n := by
  unfold dipoleWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hkn : x n k = x k n := hx k n
  rw [hkn]
  ring

/-- The summed oscillator strength is `2 mₑ` times the sum-rule kernel over `ℏ²`. -/
theorem trkSum_eq (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N) :
    trkSum me hbarSq E x n = 2 * me * dipoleWeight E x n / hbarSq := by
  unfold trkSum oscillatorStrength dipoleWeight
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]

/-- Thomas–Reiche–Kuhn sum rule: if the diagonal double commutator takes its
canonical value `ℏ²/mₑ`, the oscillator strengths out of `n`, summed over the
complete basis, add up to one. -/
theorem trk_sum_rule {me hbarSq : ℝ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hcanon : CanonicalCommutator me hbarSq E x n) :
    trkSum me hbarSq E x n = 1 := by
  rw [trkSum_eq]
  unfold CanonicalCommutator doubleCommutatorDiag at hcanon
  have hd : dipoleWeight E x n = hbarSq / (2 * me) := by
    field_simp at hcanon ⊢
    linarith [hcanon]
  rw [hd]
  field_simp

/-- For `N` independent electrons, each satisfying the sum rule, the one-coordinate
sum of oscillator strengths is `N`. -/
theorem trk_total_independent {N : ℕ} (me hbarSq : ℝ) (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (E : Fin N → Fin N → ℝ) (x : Fin N → Fin N → Fin N → ℝ) (n : Fin N)
    (hcanon : ∀ i, CanonicalCommutator me hbarSq (E i) (x i) n) :
    ∑ i, trkSum me hbarSq (E i) (x i) n = (N : ℝ) := by
  have h1 : ∀ i, trkSum me hbarSq (E i) (x i) n = 1 :=
    fun i => trk_sum_rule (E i) (x i) n hme hh (hcanon i)
  simp [h1]

/-- For an isotropic three-dimensional one-electron system, whose three Cartesian
directions each saturate the sum rule, the summed vector oscillator strength is
three. -/
theorem trk_isotropic_3d (me hbarSq : ℝ) (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → Fin 3 → ℝ) (n : Fin 3)
    (hcanon : ∀ d, CanonicalCommutator me hbarSq (E d) (x d) n) :
    ∑ d, trkSum me hbarSq (E d) (x d) n = 3 := by
  have h1 : ∀ d, trkSum me hbarSq (E d) (x d) n = 1 :=
    fun d => trk_sum_rule (E d) (x d) n hme hh (hcanon d)
  simp [h1]

/-- Kernel tie-in: an energy in joule round-trips through the kernel SI-unit
interface, the convention under which `E k`, `ℏ²` and the strengths are read. -/
theorem energy_in_joule (E : ℝ) :
    ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.joule
        (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.joule E) = E :=
  ChemLean.Kernel.SIUnit.valueIn_ofValue ChemLean.Kernel.SIUnit.joule E

/-- Energies and matrix elements of the two-level witness: `E = (0, 1)`. -/
private def Ew : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- Position matrix of the two-level witness: `x 0 1 = x 1 0 = 2`, diagonal zero. -/
private def xw : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 2

/-- Position matrix of the truncated (diagonal-only) witness: `x = 0`. -/
private def xzero : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- Nonvanishing witness: a saturated two-level system with `mₑ = 1`, `ℏ² = 8` and
`x 0 1 = 2` has `⟨0|[x,[H,x]]|0⟩ = 2·1·4 = 8 = ℏ²/mₑ` and total strength one. -/
theorem witness_two_level :
    doubleCommutatorDiag Ew xw 0 = (8 : ℝ) / 1 ∧ trkSum 1 8 Ew xw 0 = 1 := by
  refine ⟨?_, ?_⟩
  · unfold doubleCommutatorDiag dipoleWeight
    simp [Ew, xw, Fin.sum_univ_two]
    norm_num
  · unfold trkSum oscillatorStrength
    simp [Ew, xw, Fin.sum_univ_two]
    norm_num

/-- Hypothesis necessity: with a diagonal-only position matrix (a truncated basis
of one state per energy) the summed strength is `0`, not `1`, so the rule needs
the off-diagonal completeness contribution. -/
theorem witness_truncated_fails :
    trkSum 1 8 Ew xzero 0 = 0 ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  unfold trkSum oscillatorStrength
  simp [Ew, xzero]

end TRK
end Proofs

section Statements
/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule: statements

Card-facing restatements of theory card `TH-000088`, one `card_*` theorem per
sentence of the card.
-/

namespace TRK

namespace Card

/-- Card: `⟨n|[x̂,[Ĥ,x̂]]|n⟩ = ℏ²/mₑ` — the diagonal double commutator, computed from
the commutator entries in the energy eigenbasis, is twice the sum-rule kernel. -/
theorem card_double_commutator {E : Fin N → ℝ} {x : Fin N → Fin N → ℝ} {n : Fin N}
    (hx : HermitianElements x) :
    (∑ k, (x n k * ((E k - E n) * x k n) - ((E n - E k) * x n k) * x k n))
      = 2 * dipoleWeight E x n :=
  double_commutator_diag_eq E x n hx

/-- Card: summing `f k n = 2mₑ ω_kn |⟨k|x̂|n⟩|²/ℏ` over every final state `k`,
including those below `n`, gives one. -/
theorem card_trk_sum_rule {me hbarSq : ℝ} {E : Fin N → ℝ} {x : Fin N → Fin N → ℝ}
    {n : Fin N} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hcanon : CanonicalCommutator me hbarSq E x n) :
    trkSum me hbarSq E x n = 1 :=
  trk_sum_rule E x n hme hh hcanon

/-- Card: for `N` independent electrons the corresponding one-coordinate sum is `N`. -/
theorem card_trk_total_independent {N : ℕ} {me hbarSq : ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    {E : Fin N → Fin N → ℝ} {x : Fin N → Fin N → Fin N → ℝ} {n : Fin N}
    (hcanon : ∀ i, CanonicalCommutator me hbarSq (E i) (x i) n) :
    ∑ i, trkSum me hbarSq (E i) (x i) n = (N : ℝ) :=
  trk_total_independent me hbarSq hme hh E x n hcanon

/-- Card: for an isotropic three-dimensional one-electron system the summed vector
oscillator strength is `3`. -/
theorem card_trk_isotropic_3d {me hbarSq : ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    {E : Fin 3 → Fin 3 → ℝ} {x : Fin 3 → Fin 3 → Fin 3 → ℝ} {n : Fin 3}
    (hcanon : ∀ d, CanonicalCommutator me hbarSq (E d) (x d) n) :
    ∑ d, trkSum me hbarSq (E d) (x d) n = 3 :=
  trk_isotropic_3d me hbarSq hme hh E x n hcanon

end Card

end TRK
end Statements
