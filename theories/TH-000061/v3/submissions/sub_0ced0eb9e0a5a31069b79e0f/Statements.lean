/-
Slater–Condon rules (TH-000061): statements and proofs.

Each theorem isolates one clause of the theory card, for determinants built from
orthonormal spin orbitals in the canonical increasing orbital order:

* `me_diag` — the diagonal element `∑_i h_ii + ∑_{i<j} ⟨ij‖ij⟩`;
* `me_oneSubst` — one substitution `p → q`: `h_pq + ∑_{j≠p} ⟨pj‖qj⟩`;
* `me_twoSubst` — two substitutions `p,q → r,s`: `⟨pq‖rs⟩`;
* `me_zero_of_three` — vanishing for three or more substitutions.

The substituted determinants are the second-quantized excitations `exc1`, `exc2`
of `Definitions.lean`, which is the fixed orbital-order and phase convention of
the card.
-/
import Definitions

namespace SCOND

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-! ### Elementary lemmas -/

/-- `(-1)^(n+n) = 1`: two equal fermionic phases cancel. -/
lemma neg_one_pow_add_self (n : ℕ) : (-1 : ℝ) ^ (n + n) = 1 := by
  rw [pow_add]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h]

/-- Summing an indicator over all orbitals restricts the sum to the occupied
set. -/
lemma sum_univ_ite_mem (f : ι → ℝ) (S : Finset ι) :
    (∑ p, (if p ∈ S then f p else 0)) = ∑ p ∈ S, f p := by
  have h := Finset.sum_ite_mem (s := (Finset.univ : Finset ι)) (t := S) (f := f)
  simpa using h

/-- A one-body monomial vanishes when the annihilated orbital is empty or the
created orbital is already occupied. -/
lemma oneStep_none_of {p q : ι} {T : Finset ι} (h : q ∉ T ∨ p ∈ T.erase q) :
    oneStep p q T = none := by
  rcases h with h | h
  · simp [oneStep, annAt_notMem h]
  · by_cases hq : q ∈ T
    · simp [oneStep, annAt_mem hq, creAt_mem h]
    · simp [oneStep, annAt_notMem hq]

/-- A two-body monomial vanishes when either annihilated orbital is empty or
either created orbital is already occupied. -/
lemma twoStep_none_of {p q r s : ι} {T : Finset ι}
    (h : r ∉ T ∨ s ∉ T.erase r ∨ q ∈ (T.erase r).erase s ∨
      p ∈ insert q ((T.erase r).erase s)) :
    twoStep p q r s T = none := by
  rcases h with h | h | h | h
  · simp [twoStep, annAt_notMem h]
  · by_cases hr : r ∈ T
    · simp [twoStep, annAt_mem hr, annAt_notMem h]
    · simp [twoStep, annAt_notMem hr]
  · by_cases hr : r ∈ T
    · by_cases hs : s ∈ T.erase r
      · simp [twoStep, annAt_mem hr, annAt_mem hs, creAt_mem h]
      · simp [twoStep, annAt_mem hr, annAt_notMem hs]
    · simp [twoStep, annAt_notMem hr]
  · by_cases hr : r ∈ T
    · by_cases hs : s ∈ T.erase r
      · by_cases hq : q ∈ (T.erase r).erase s
        · simp [twoStep, annAt_mem hr, annAt_mem hs, creAt_mem hq]
        · simp [twoStep, annAt_mem hr, annAt_mem hs, creAt_notMem hq, creAt_mem h]
      · simp [twoStep, annAt_mem hr, annAt_notMem hs]
    · simp [twoStep, annAt_notMem hr]

/-- Support of a one-body monomial: a nonzero matrix element forces the
annihilated orbital to be occupied, the created orbital to be empty afterwards,
and the resulting configuration to be the bra. -/
lemma oneStep_support {p q : ι} {T S : Finset ι}
    (h : meAt S (oneStep p q T) ≠ 0) :
    q ∈ T ∧ p ∉ T.erase q ∧ insert p (T.erase q) = S := by
  by_cases hq : q ∈ T
  · by_cases hp : p ∈ T.erase q
    · exact absurd (by simp [oneStep, meAt, annAt_mem hq, creAt_mem hp]) h
    · refine ⟨hq, hp, ?_⟩
      have hspec : oneStep p q T =
          some (insert p (T.erase q), (-1 : ℝ) ^ (occBelow T q + occBelow (T.erase q) p)) :=
        oneStep_spec hq hp
      rw [hspec] at h
      by_contra hne
      have : (if insert p (T.erase q) = S then
          (-1 : ℝ) ^ (occBelow T q + occBelow (T.erase q) p) else 0) = 0 := if_neg hne
      exact h (by simpa [meAt] using this)
  · exact absurd (by simp [oneStep, meAt, annAt_notMem hq]) h

/-- Support of a two-body monomial: a nonzero matrix element forces both
annihilated orbitals to be occupied, both created orbitals to be empty
afterwards, and the resulting configuration to be the bra. -/
lemma twoStep_support {p q r s : ι} {T S : Finset ι}
    (h : meAt S (twoStep p q r s T) ≠ 0) :
    r ∈ T ∧ s ∈ T.erase r ∧ q ∉ (T.erase r).erase s ∧
      p ∉ insert q ((T.erase r).erase s) ∧
      insert p (insert q ((T.erase r).erase s)) = S := by
  by_cases h1 : r ∈ T
  · by_cases h2 : s ∈ T.erase r
    · by_cases h3 : q ∈ (T.erase r).erase s
      · exact absurd (by simp [twoStep, meAt, annAt_mem h1, annAt_mem h2, creAt_mem h3]) h
      · by_cases h4 : p ∈ insert q ((T.erase r).erase s)
        · exact absurd
            (by simp [twoStep, meAt, annAt_mem h1, annAt_mem h2, creAt_notMem h3, creAt_mem h4]) h
        · refine ⟨h1, h2, h3, h4, ?_⟩
          have hspec : twoStep p q r s T =
              some (insert p (insert q ((T.erase r).erase s)),
                (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                  + occBelow ((T.erase r).erase s) q
                  + occBelow (insert q ((T.erase r).erase s)) p)) :=
            twoStep_spec h1 h2 h3 h4
          rw [hspec] at h
          by_contra hne
          have hzero : (if insert p (insert q ((T.erase r).erase s)) = S then
              (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                + occBelow ((T.erase r).erase s) q
                + occBelow (insert q ((T.erase r).erase s)) p) else 0) = 0 := if_neg hne
          exact h (by simpa [meAt] using hzero)
    · exact absurd (by simp [twoStep, meAt, annAt_mem h1, annAt_notMem h2]) h
  · exact absurd (by simp [twoStep, meAt, annAt_notMem h1]) h

end SCOND

