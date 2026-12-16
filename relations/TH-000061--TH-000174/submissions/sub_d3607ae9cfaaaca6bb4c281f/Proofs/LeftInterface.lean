/-
Interface copy — LEFT theory.

Source: TH-000061 "Slater–Condon Rules" (abbrev SCOND),
theory_version = 3, submission_id = sub_0ced0eb9e0a5a31069b79e0f,
repo_commit = eacc58fa4d50274104c0745a48580dab61d24666,
repo_path = theories/TH-000061/v3/submissions/sub_0ced0eb9e0a5a31069b79e0f.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Statements.lean` and `Proofs.lean` (in dependency order); only the local
`import` lines were hoisted to the top. No declaration name or signature is
changed and no proof is edited.
-/

import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum


/-
Slater–Condon rules (TH-000061), definitions.

The theory card evaluates matrix elements of
`Ĥ = ∑_i ĥ_i + ∑_{i<j} r_{ij}^{-1}` between Slater determinants built from
orthonormal spin-orbitals, in a fixed orbital-order and phase convention.

The artifact uses the standard occupation-number representation of the fermionic
Fock space: a determinant is the finite set `S : Finset ι` of occupied spin
orbitals, written in the canonical increasing orbital order, and the ladder
operators act by

* `a_p |T⟩ = (-1)^{#(T ∩ {<p})} |T \ {p}⟩` when `p ∈ T`, and `0` otherwise;
* `a_p† |T⟩ = (-1)^{#(T ∩ {<p})} |T ∪ {p}⟩` when `p ∉ T`, and `0` otherwise.

The Hamiltonian is the second-quantized operator

`Ĥ = ∑_{p q} h_{pq} a_p† a_q + (1/2) ∑_{p q r s} ⟨pq|rs⟩ a_p† a_q† a_s a_r`

with the one-electron integrals `h_{pq} = ⟨p|ĥ|q⟩` and the two-electron
integrals `⟨pq|rs⟩` in physicist notation; `wbar` is the antisymmetrized
combination `⟨pq‖rs⟩ = ⟨pq|rs⟩ - ⟨pq|sr⟩`.  The map `me` is the matrix element
`⟨Φ_S|Ĥ|Φ_T⟩` of that operator; `exc1` and `exc2` are the substituted
determinants `a_q† a_p |Φ_S⟩` and `a_r† a_s† a_q a_p |Φ_S⟩`, which is exactly the
fixed phase convention of the card.

Analytic content (the four Slater–Condon rules) lives in `Statements.lean` and
`Proofs.lean`.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace SCOND

open Finset

variable {ι : Type*} [DecidableEq ι] [LinearOrder ι]

/-! ### Occupation-number bookkeeping -/

/-- Position of `p` in the canonical increasing order of the occupation set `S`:
the number of occupied spin orbitals that precede `p`.  Its power of `-1` is the
fermionic phase picked up by `a_p†` and by `a_p`. -/
def occBelow (S : Finset ι) (p : ι) : ℕ := (S.filter fun t => t < p).card

/-- Removing `p` does not change the number of occupied orbitals below `p`. -/
lemma occBelow_erase_self (S : Finset ι) (p : ι) :
    occBelow (S.erase p) p = occBelow S p := by
  unfold occBelow
  congr 1
  ext t
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩

/-- Erasing an occupied orbital `q ≠ p` lowers the count of occupied orbitals
below `p` by one exactly when `q < p`. -/
lemma occBelow_erase_of_mem {S : Finset ι} {p q : ι} (hq : q ∈ S) :
    occBelow (S.erase q) p = occBelow S p - (if q < p then 1 else 0) := by
  have hfilter : (S.erase q).filter (fun t => t < p) = (S.filter fun t => t < p).erase q := by
    ext t
    simp only [mem_filter, mem_erase]
    tauto
  unfold occBelow
  rw [hfilter, card_erase_eq_ite]
  by_cases hqp : q < p
  · simp [hqp, mem_filter, hq]
  · simp [hqp, mem_filter]

/-- Inserting an empty orbital `p` into `S` raises the count of occupied
orbitals below `q` by one exactly when `p < q`. -/
lemma occBelow_insert_of_notMem {S : Finset ι} {p q : ι} (h : p ∉ S) :
    occBelow (insert p S) q = occBelow S q + (if p < q then 1 else 0) := by
  unfold occBelow
  rw [filter_insert]
  by_cases hpq : p < q
  · have hmem : p ∉ S.filter (fun t => t < q) := fun hh => h (mem_filter.mp hh).1
    simp [hpq, card_insert_of_notMem hmem]
  · simp [hpq]

/-- Erasing an occupied orbital `q` lowers the count of occupied orbitals below
`p` by one exactly when `q < p`, stated in subtraction-free form. -/
lemma occBelow_erase_add {S : Finset ι} {p q : ι} (hq : q ∈ S) :
    occBelow (S.erase q) p + (if q < p then 1 else 0) = occBelow S p := by
  have h := occBelow_erase_of_mem (p := p) hq
  by_cases hqp : q < p
  · rw [if_pos hqp, h, if_pos hqp]
    have hpos : 1 ≤ occBelow S p := by
      unfold occBelow
      exact Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hqp⟩⟩
    omega
  · rw [if_neg hqp, Nat.add_zero, h, if_neg hqp]
    omega

/-! ### Ladder operators on the occupation-number basis -/

/-- The annihilation operator `a_p` applied to the basis determinant `T`: the
new occupation set together with the fermionic phase, or `none` when `p` is
empty. -/
def annAt (p : ι) (T : Finset ι) : Option (Finset ι × ℝ) :=
  if p ∈ T then some (T.erase p, (-1 : ℝ) ^ occBelow T p) else none

/-- The creation operator `a_p†` applied to the basis determinant `T`: the new
occupation set together with the fermionic phase, or `none` when `p` is already
occupied. -/
def creAt (p : ι) (T : Finset ι) : Option (Finset ι × ℝ) :=
  if p ∈ T then none else some (insert p T, (-1 : ℝ) ^ occBelow T p)

/-- Evaluation of the annihilation step on an occupied orbital. -/
lemma annAt_mem {p : ι} {T : Finset ι} (h : p ∈ T) :
    annAt p T = some (T.erase p, (-1 : ℝ) ^ occBelow T p) := by
  simp [annAt, h]

/-- Evaluation of the annihilation step on an empty orbital. -/
lemma annAt_notMem {p : ι} {T : Finset ι} (h : p ∉ T) : annAt p T = none := by
  simp [annAt, h]

/-- Evaluation of the creation step on an empty orbital. -/
lemma creAt_notMem {p : ι} {T : Finset ι} (h : p ∉ T) :
    creAt p T = some (insert p T, (-1 : ℝ) ^ occBelow T p) := by
  simp [creAt, h]

/-- Evaluation of the creation step on an occupied orbital (Pauli principle). -/
lemma creAt_mem {p : ι} {T : Finset ι} (h : p ∈ T) : creAt p T = none := by
  simp [creAt, h]

/-- The one-body monomial `a_p† a_q` acting on a basis determinant. -/
def oneStep (p q : ι) (T : Finset ι) : Option (Finset ι × ℝ) :=
  match annAt q T with
  | none => none
  | some a => match creAt p a.1 with
    | none => none
    | some c => some (c.1, a.2 * c.2)

/-- The two-body monomial `a_p† a_q† a_s a_r` acting on a basis determinant. -/
def twoStep (p q r s : ι) (T : Finset ι) : Option (Finset ι × ℝ) :=
  match annAt r T with
  | none => none
  | some a1 => match annAt s a1.1 with
    | none => none
    | some a2 => match creAt q a2.1 with
      | none => none
      | some c1 => match creAt p c1.1 with
        | none => none
        | some c2 => some (c2.1, a1.2 * a2.2 * c1.2 * c2.2)

/-- Matrix element `⟨Φ_S| M |Φ_T⟩` of a ladder monomial `M` between the
determinant `S` and the basis determinant `T`.  Because the determinant basis is
orthonormal, only the component of `M|Φ_T⟩` along `Φ_S` survives. -/
def meAt (S : Finset ι) : Option (Finset ι × ℝ) → ℝ
  | none => 0
  | some (T, c) => if T = S then c else 0

/-- Evaluation of `a_p† a_q` on a basis determinant: the resulting occupation
set and the total fermionic phase. -/
lemma oneStep_spec {p q : ι} {T : Finset ι} (hq : q ∈ T) (hp : p ∉ T.erase q) :
    oneStep p q T =
      some (insert p (T.erase q), (-1 : ℝ) ^ (occBelow T q + occBelow (T.erase q) p)) := by
  simp only [oneStep, annAt_mem hq, creAt_notMem hp, pow_add]

/-- Evaluation of `a_p† a_q† a_s a_r` on a basis determinant: the resulting
occupation set and the total fermionic phase. -/
lemma twoStep_spec {p q r s : ι} {T : Finset ι} (h1 : r ∈ T) (h2 : s ∈ T.erase r)
    (h3 : q ∉ (T.erase r).erase s) (h4 : p ∉ insert q ((T.erase r).erase s)) :
    twoStep p q r s T =
      some (insert p (insert q ((T.erase r).erase s)),
        (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
          + occBelow ((T.erase r).erase s) q + occBelow (insert q ((T.erase r).erase s)) p)) := by
  simp only [twoStep, annAt_mem h1, annAt_mem h2, creAt_notMem h3, creAt_notMem h4,
    pow_add, add_assoc]
  ring_nf

/-! ### Two-electron integrals and the second-quantized Hamiltonian -/

/-- The antisymmetrized two-electron integral `⟨pq‖rs⟩ = ⟨pq|rs⟩ - ⟨pq|sr⟩`. -/
def wbar (w : ι → ι → ι → ι → ℝ) (p q r s : ι) : ℝ := w p q r s - w p q s r

section Fock

variable [Fintype ι]

/-- Matrix element `⟨Φ_S|Ĥ|Φ_T⟩` of the second-quantized Hamiltonian

`Ĥ = ∑_{p q} h_{pq} a_p† a_q + (1/2) ∑_{p q r s} ⟨pq|rs⟩ a_p† a_q† a_s a_r`

between the determinants of the occupation sets `S` and `T`. -/
noncomputable def me (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) (S T : Finset ι) : ℝ :=
  (∑ p, ∑ q, h p q * meAt S (oneStep p q T)) +
    (1 / 2 : ℝ) * ∑ p, ∑ q, ∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s T)

/-- Matrix element of `Ĥ` between `Φ_S` and a determinant carrying an explicit
phase, i.e. the state `λ • Φ_T`. -/
noncomputable def mePhased (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) (S : Finset ι) :
    Option (Finset ι × ℝ) → ℝ
  | none => 0
  | some (T, c) => c * me h w S T

end Fock

/-- The substituted determinant `Φ_p^q = a_q† a_p |Φ_S⟩` (one spin-orbital
substitution `p → q`), with the phase inherited from the canonical orbital
order. -/
def exc1 (S : Finset ι) (p q : ι) : Option (Finset ι × ℝ) := oneStep q p S

/-- The doubly substituted determinant `Φ_{pq}^{rs} = a_r† a_s† a_q a_p |Φ_S⟩`
(substitutions `p → r` and `q → s`), with the phase inherited from the canonical
orbital order. -/
def exc2 (S : Finset ι) (p q r s : ι) : Option (Finset ι × ℝ) := twoStep r s p q S

/-- Convention record of the matrix-element calculus: the symbol, the energy
unit (atomic units, hartree) and the reference (the vacuum-normalized
occupation-number determinants in canonical increasing orbital order). -/
def scondConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "⟨Φ_S|Ĥ|Φ_T⟩"
    unit := "Eh (atomic units)"
    reference := "orthonormal occupation-number determinants in canonical increasing orbital order" }

end SCOND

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


/-
**Slater–Condon rules**: proofs of the diagonal rule, the one- and
two-substitution rules, and the vanishing of matrix elements for three or more
substitutions, together with the bundled main theorem `SCOND.slater_condon`.
-/

namespace SCOND

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
/-
Anticommutation of the fermionic ladder operators, expressed as the sign
relation between `a_p† a_q† a_s a_r` and its reordered monomials.

`twoStep_swap_cre` swaps the two creation operators, `twoStep_swap_ann` swaps
the two annihilation operators; in both cases the matrix element changes sign.
-/




/-- The creation pair anticommutes: `a_p† a_q† = - a_q† a_p†`. -/
lemma twoStep_swap_cre {p q r s : ι} {T : Finset ι} (S : Finset ι) :
    meAt S (twoStep p q r s T) = - meAt S (twoStep q p r s T) := by
  by_cases h1 : r ∈ T
  · by_cases h2 : s ∈ T.erase r
    · by_cases hp : p ∈ (T.erase r).erase s
      · by_cases hq : q ∈ (T.erase r).erase s
        · have eL : twoStep p q r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inl hq)))
          have eR : twoStep q p r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inl hp)))
          rw [eL, eR]; simp [meAt]
        · have eL : twoStep p q r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inr (mem_insert_of_mem hp))))
          have eR : twoStep q p r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inl hp)))
          rw [eL, eR]; simp [meAt]
      · by_cases hq : q ∈ (T.erase r).erase s
        · have eL : twoStep p q r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inl hq)))
          have eR : twoStep q p r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inr (mem_insert_of_mem hq))))
          rw [eL, eR]; simp [meAt]
        · by_cases hpq : p = q
          · subst hpq
            have eL : twoStep p p r s T = none :=
              twoStep_none_of (Or.inr (Or.inr (Or.inr (mem_insert_self p _))))
            simp [meAt, eL]
          · have hspecL : twoStep p q r s T =
                some (insert p (insert q ((T.erase r).erase s)),
                  (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase r).erase s) q
                    + occBelow (insert q ((T.erase r).erase s)) p)) :=
              twoStep_spec h1 h2 hq
                (fun hh => hp (mem_of_mem_insert_of_ne hh hpq))
            have hspecR : twoStep q p r s T =
                some (insert q (insert p ((T.erase r).erase s)),
                  (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase r).erase s) p
                    + occBelow (insert p ((T.erase r).erase s)) q)) :=
              twoStep_spec h1 h2 hp
                (fun hh => hq (mem_of_mem_insert_of_ne hh (Ne.symm hpq)))
            have e1 : occBelow (insert q ((T.erase r).erase s)) p
                = occBelow ((T.erase r).erase s) p + (if q < p then 1 else 0) :=
              occBelow_insert_of_notMem hq
            have e2 : occBelow (insert p ((T.erase r).erase s)) q
                = occBelow ((T.erase r).erase s) q + (if p < q then 1 else 0) :=
              occBelow_insert_of_notMem hp
            have hsign : (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                  + occBelow ((T.erase r).erase s) q
                  + occBelow (insert q ((T.erase r).erase s)) p)
                = - (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                  + occBelow ((T.erase r).erase s) p
                  + occBelow (insert p ((T.erase r).erase s)) q) := by
              have hEL : occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase r).erase s) q
                    + occBelow (insert q ((T.erase r).erase s)) p
                  = (occBelow T r + occBelow (T.erase r) s
                      + occBelow ((T.erase r).erase s) p
                      + occBelow ((T.erase r).erase s) q)
                    + (if q < p then 1 else 0) := by
                rw [e1]; ring
              have hER : occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase r).erase s) p
                    + occBelow (insert p ((T.erase r).erase s)) q
                  = (occBelow T r + occBelow (T.erase r) s
                      + occBelow ((T.erase r).erase s) p
                      + occBelow ((T.erase r).erase s) q)
                    + (if p < q then 1 else 0) := by
                rw [e2]; ring
              rw [hEL, hER]
              by_cases hlt : p < q
              · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, Nat.add_zero, pow_succ]
                ring
              · have hgt : q < p := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hpq)
                rw [if_pos hgt, if_neg hlt, pow_succ]
                ring
            rw [hspecL, hspecR]
            have hins : insert p (insert q ((T.erase r).erase s))
                = insert q (insert p ((T.erase r).erase s)) := insert_comm p q _
            by_cases hcase : insert p (insert q ((T.erase r).erase s)) = S
            · have hcase' : insert q (insert p ((T.erase r).erase s)) = S := by
                rw [← hins]; exact hcase
              simp [meAt, hcase, hcase', hsign]
            · have hcase' : insert q (insert p ((T.erase r).erase s)) ≠ S := by
                rw [← hins]; exact hcase
              simp [meAt, hcase, hcase']
    · have eL : twoStep p q r s T = none :=
        twoStep_none_of (Or.inr (Or.inl h2))
      have eR : twoStep q p r s T = none :=
        twoStep_none_of (Or.inr (Or.inl h2))
      rw [eL, eR]; simp [meAt]
  · have eL : twoStep p q r s T = none := twoStep_none_of (Or.inl h1)
    have eR : twoStep q p r s T = none := twoStep_none_of (Or.inl h1)
    rw [eL, eR]; simp [meAt]


/-
Annihilation-pair anticommutation, and the set-theoretic normal form of a
configuration that differs from the reference by two removed orbitals.
-/




/-- Removing `a` then `b` removes the pair `{a,b}`. -/
lemma erase_erase_eq_sdiff (S : Finset ι) (a b : ι) :
    (S.erase a).erase b = S \ {a, b} := by
  ext x
  simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton, not_or]
  tauto

/-- If `S` is obtained from `A` by inserting two orbitals that are not in `A`,
then `A` is the complement of that pair in `S`. -/
lemma sdiff_pair_eq {a b : ι} {A S : Finset ι} (h : insert a (insert b A) = S)
    (ha : a ∉ A) (hb : b ∉ A) : S \ {a, b} = A := by
  rw [← h]
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨hx, hxa, hxb⟩
    rcases hx with rfl | rfl | hx
    · exact absurd rfl hxa
    · exact absurd rfl hxb
    · exact hx
  · rintro hx
    exact ⟨Or.inr (Or.inr hx), fun h => ha (h ▸ hx), fun h => hb (h ▸ hx)⟩

/-- The annihilation pair anticommutes: `a_s a_r = - a_r a_s`. -/
lemma twoStep_swap_ann {p q r s : ι} {T : Finset ι} (S : Finset ι) :
    meAt S (twoStep p q r s T) = - meAt S (twoStep p q s r T) := by
  by_cases h1 : r ∈ T
  · by_cases h2 : s ∈ T.erase r
    · have hrs : r ≠ s := by
        rintro rfl
        exact (notMem_erase r T) h2
      have hsr_mem : s ∈ T := mem_of_mem_erase h2
      have hr_mem : r ∈ T.erase s := mem_erase.mpr ⟨hrs, h1⟩
      have hAB : (T.erase r).erase s = (T.erase s).erase r := by
        rw [erase_erase_eq_sdiff, erase_erase_eq_sdiff, pair_comm]
      by_cases hq : q ∈ (T.erase r).erase s
      · have eL : twoStep p q r s T = none :=
          twoStep_none_of (Or.inr (Or.inr (Or.inl hq)))
        have eR : twoStep p q s r T = none :=
          twoStep_none_of (Or.inr (Or.inr (Or.inl (hAB ▸ hq))))
        rw [eL, eR]; simp [meAt]
      · by_cases hp : p ∈ insert q ((T.erase r).erase s)
        · have eL : twoStep p q r s T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inr hp)))
          have eR : twoStep p q s r T = none :=
            twoStep_none_of (Or.inr (Or.inr (Or.inr (hAB ▸ hp))))
          rw [eL, eR]; simp [meAt]
        · have hspecL : twoStep p q r s T =
              some (insert p (insert q ((T.erase r).erase s)),
                (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                  + occBelow ((T.erase r).erase s) q
                  + occBelow (insert q ((T.erase r).erase s)) p)) :=
            twoStep_spec h1 h2 hq hp
          have hspecR : twoStep p q s r T =
              some (insert p (insert q ((T.erase s).erase r)),
                (-1 : ℝ) ^ (occBelow T s + occBelow (T.erase s) r
                  + occBelow ((T.erase s).erase r) q
                  + occBelow (insert q ((T.erase s).erase r)) p)) :=
            twoStep_spec hsr_mem hr_mem (hAB ▸ hq) (hAB ▸ hp)
          have hsign : (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s
                + occBelow ((T.erase r).erase s) q
                + occBelow (insert q ((T.erase r).erase s)) p)
              = - (-1 : ℝ) ^ (occBelow T s + occBelow (T.erase s) r
                + occBelow ((T.erase s).erase r) q
                + occBelow (insert q ((T.erase s).erase r)) p) := by
            rw [hAB]
            by_cases hlt : r < s
            · have hA1 : occBelow (T.erase r) s + 1 = occBelow T s := by
                have h := occBelow_erase_add (S := T) (p := s) (q := r) h1
                rwa [if_pos hlt] at h
              have hA2 : occBelow (T.erase s) r = occBelow T r := by
                have h := occBelow_erase_add (S := T) (p := r) (q := s) hsr_mem
                rwa [if_neg (not_lt.mpr hlt.le), Nat.add_zero] at h
              have hee : occBelow T s + occBelow (T.erase s) r
                    + occBelow ((T.erase s).erase r) q
                    + occBelow (insert q ((T.erase s).erase r)) p
                  = (occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase s).erase r) q
                    + occBelow (insert q ((T.erase s).erase r)) p) + 1 := by
                omega
              rw [hee, pow_succ]
              ring
            · have hsr : s < r := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hrs)
              have hA2 : occBelow (T.erase s) r + 1 = occBelow T r := by
                have h := occBelow_erase_add (S := T) (p := r) (q := s) hsr_mem
                rwa [if_pos hsr] at h
              have hA1 : occBelow (T.erase r) s = occBelow T s := by
                have h := occBelow_erase_add (S := T) (p := s) (q := r) h1
                rwa [if_neg (not_lt.mpr hsr.le), Nat.add_zero] at h
              have hee : occBelow T r + occBelow (T.erase r) s
                    + occBelow ((T.erase s).erase r) q
                    + occBelow (insert q ((T.erase s).erase r)) p
                  = (occBelow T s + occBelow (T.erase s) r
                    + occBelow ((T.erase s).erase r) q
                    + occBelow (insert q ((T.erase s).erase r)) p) + 1 := by
                omega
              rw [hee, pow_succ]
              ring
          rw [hspecL, hspecR]
          have hins : insert p (insert q ((T.erase r).erase s))
              = insert p (insert q ((T.erase s).erase r)) := by rw [hAB]
          by_cases hcase : insert p (insert q ((T.erase r).erase s)) = S
          · have hcase' : insert p (insert q ((T.erase s).erase r)) = S := by
              rw [← hins]; exact hcase
            simp [meAt, hcase, hcase', hsign]
          · have hcase' : insert p (insert q ((T.erase s).erase r)) ≠ S := by
              rw [← hins]; exact hcase
            simp [meAt, hcase, hcase']
    · have eL : twoStep p q r s T = none :=
        twoStep_none_of (Or.inr (Or.inl h2))
      by_cases hs : s ∈ T
      · have hs_eq : s = r := by
          by_contra hne
          exact h2 (mem_erase.mpr ⟨hne, hs⟩)
        have eR : twoStep p q s r T = none := by
          apply twoStep_none_of
          rw [hs_eq]
          exact Or.inr (Or.inl (by simp))
        rw [eL, eR]; simp [meAt]
      · have eR : twoStep p q s r T = none := twoStep_none_of (Or.inl hs)
        rw [eL, eR]; simp [meAt]
  · have eL : twoStep p q r s T = none := twoStep_none_of (Or.inl h1)
    have eR : twoStep p q s r T = none := by
      apply twoStep_none_of
      exact Or.inr (Or.inl (fun h => h1 (mem_of_mem_erase h)))
    rw [eL, eR]; simp [meAt]


/-
Off-diagonal sums: a symmetric kernel summed over ordered distinct pairs is
twice the sum over increasing pairs.
-/




/-- For a symmetric kernel, the sum over ordered pairs of distinct indices is
twice the sum over increasing pairs. -/
lemma sum_offdiag_eq_two_mul (f : ι → ι → ℝ) (S : Finset ι)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else f i j))
      = 2 * ∑ i ∈ S, ∑ j ∈ S, (if i < j then f i j else 0) := by
  have hpoint : ∀ i ∈ S, ∀ j ∈ S, (if i = j then (0 : ℝ) else f i j)
      = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i _ j _
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg h.not_gt, if_neg (ne_of_lt h)]; ring
    · subst h; simp
    · rw [if_neg h.not_gt, if_pos h, if_neg (ne_of_gt h)]; ring
  calc (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else f i j))
      = ∑ i ∈ S, ∑ j ∈ S,
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpoint i hi j hj
    _ = (∑ i ∈ S, ∑ j ∈ S, (if i < j then f i j else 0))
        + (∑ i ∈ S, ∑ j ∈ S, (if j < i then f i j else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i ∈ S, ∑ j ∈ S, (if i < j then f i j else 0)) := by
        have hswap : (∑ i ∈ S, ∑ j ∈ S, (if j < i then f i j else 0))
            = (∑ i ∈ S, ∑ j ∈ S, (if i < j then f i j else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : a < b
          · rw [if_pos h, if_pos h, hsym b a]
          · rw [if_neg h, if_neg h]
        rw [hswap]
        ring


/-
Auxiliary lemmas for the Slater–Condon proofs (scratch development file).
-/




/-- `(-1)^(2m) = 1`. -/
lemma neg_one_pow_two_mul (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [two_mul]
  exact neg_one_pow_add_self m

/-! ### The diagonal one-body matrix element -/

/-- Diagonal matrix element of `a_p† a_q` between `Φ_S` and itself. -/
lemma meAt_oneStep_diag {p q : ι} {S : Finset ι} :
    meAt S (oneStep p q S) = if p = q then (if p ∈ S then (1 : ℝ) else 0) else 0 := by
  by_cases hq : q ∈ S
  · by_cases hpq : p = q
    · subst hpq
      have hmem : p ∉ S.erase p := by simp
      rw [oneStep_spec hq hmem]
      have hins : insert p (S.erase p) = S := insert_erase hq
      have hphase : (-1 : ℝ) ^ (occBelow S p + occBelow (S.erase p) p) = 1 := by
        rw [occBelow_erase_self]
        exact neg_one_pow_add_self (occBelow S p)
      simp [meAt, hins, hphase, hq]
    · by_cases hp : p ∈ S.erase q
      · rw [oneStep_none_of (Or.inr hp)]
        simp [meAt, hpq]
      · have hpS : p ∉ S := by
          intro h
          exact hp (mem_erase.mpr ⟨hpq, h⟩)
        have hne : insert p (S.erase q) ≠ S := by
          intro hh
          exact hpS (hh ▸ mem_insert_self p (S.erase q))
        rw [oneStep_spec hq hp]
        simp [meAt, hne, hpq]
  · rw [oneStep_none_of (Or.inl hq)]
    have hz : meAt S none = 0 := rfl
    rw [hz]
    by_cases hpq : p = q
    · subst hpq; simp [hq]
    · simp [hpq]

/-- The one-body part of the diagonal matrix element. -/
lemma meOne_diag (h : ι → ι → ℝ) (S : Finset ι) :
    (∑ p, ∑ q, h p q * meAt S (oneStep p q S)) = ∑ i ∈ S, h i i := by
  calc (∑ p, ∑ q, h p q * meAt S (oneStep p q S))
      = ∑ p, ∑ q, h p q * (if p = q then (if p ∈ S then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [meAt_oneStep_diag]
    _ = ∑ p, h p p * (if p ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hp
          exact absurd (mem_univ p) hp
    _ = ∑ i ∈ S, h i i := by
        rw [← sum_univ_ite_mem (fun i => h i i) S]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]




/-
The vanishing rule: determinants differing by three or more spin-orbital
substitutions are not coupled by the Hamiltonian.
-/




/-- A configuration reached from `T` by one substitution differs from `T` in at
most one orbital. -/
lemma sdiff_card_le_one {S T : Finset ι} {p q : ι} (h : insert p (T.erase q) = S) :
    (S \ T).card ≤ 1 := by
  have hsub : S \ T ⊆ {p} := by
    intro x hx
    rw [mem_sdiff] at hx
    have hxS : x ∈ insert p (T.erase q) := h ▸ hx.1
    rcases mem_insert.mp hxS with rfl | hxT
    · exact mem_singleton_self x
    · exact absurd (mem_of_mem_erase hxT) hx.2
  calc (S \ T).card ≤ ({p} : Finset ι).card := card_le_card hsub
    _ = 1 := card_singleton p

/-- A configuration reached from `T` by two substitutions differs from `T` in
at most two orbitals. -/
lemma sdiff_card_le_two {S T : Finset ι} {p q r s : ι}
    (h : insert p (insert q ((T.erase r).erase s)) = S) : (S \ T).card ≤ 2 := by
  have hsub : S \ T ⊆ ({p, q} : Finset ι) := by
    intro x hx
    rw [mem_sdiff] at hx
    have hxS : x ∈ insert p (insert q ((T.erase r).erase s)) := h ▸ hx.1
    rcases mem_insert.mp hxS with rfl | hx'
    · exact mem_insert_self x {q}
    · rcases mem_insert.mp hx' with rfl | hx''
      · exact mem_insert_of_mem (mem_singleton_self x)
      · exact absurd (mem_of_mem_erase (mem_of_mem_erase hx'')) hx.2
  calc (S \ T).card ≤ ({p, q} : Finset ι).card := card_le_card hsub
    _ ≤ 2 := card_insert_le _ _

/-- **Vanishing beyond two substitutions.**  If the bra determinant `Φ_S` differs
from the ket determinant `Φ_T` in at least three spin orbitals, the Hamiltonian
matrix element vanishes. -/
theorem me_zero_of_three (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) (S T : Finset ι)
    (h3 : 3 ≤ (S \ T).card) : me h w S T = 0 := by
  have hone : (∑ p, ∑ q, h p q * meAt S (oneStep p q T)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hc : meAt S (oneStep p q T) = 0
    · simp [hc]
    · obtain ⟨-, -, hins⟩ := oneStep_support hc
      have := sdiff_card_le_one hins
      omega
  have htwo : (∑ p, ∑ q, ∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s T)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases hc : meAt S (twoStep p q r s T) = 0
    · simp [hc]
    · obtain ⟨-, -, -, -, hins⟩ := twoStep_support hc
      have := sdiff_card_le_two hins
      omega
  unfold me
  rw [hone, htwo]
  ring


/-
The diagonal two-body matrix element: `⟨Φ_S| Ĥ₂ |Φ_S⟩ = ∑_{i<j} ⟨ij‖ij⟩`.
-/




/-- **Diagonal two-body coefficient.**  When `Φ_S` is re-created with the same
ordered pair, the fermionic phase is `+1`. -/
lemma meAt_twoStep_diag_same {p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) : meAt S (twoStep p q p q S) = 1 := by
  have hq' : q ∈ S.erase p := mem_erase.mpr ⟨Ne.symm hpq, hq⟩
  have hq'' : q ∉ (S.erase p).erase q := notMem_erase q _
  have hp'' : p ∉ insert q ((S.erase p).erase q) := by
    rw [insert_erase hq']
    simp
  rw [twoStep_spec (T := S) (p := p) (q := q) (r := p) (s := q) hp hq' hq'' hp'']
  have hins1 : insert q ((S.erase p).erase q) = S.erase p := insert_erase hq'
  have hins2 : insert p (S.erase p) = S := insert_erase hp
  have e1 : occBelow ((S.erase p).erase q) q = occBelow (S.erase p) q :=
    occBelow_erase_self _ _
  have e2 : occBelow (insert q ((S.erase p).erase q)) p
      = occBelow ((S.erase p).erase q) p + (if q < p then 1 else 0) :=
    occBelow_insert_of_notMem hq''
  have e3 : occBelow ((S.erase p).erase q) p + (if q < p then 1 else 0)
      = occBelow (S.erase p) p := occBelow_erase_add hq'
  have e4 : occBelow (S.erase p) p = occBelow S p := occBelow_erase_self _ _
  have hcfg : insert p (insert q ((S.erase p).erase q)) = S := by rw [hins1, hins2]
  have hexp : occBelow S p + occBelow (S.erase p) q + occBelow ((S.erase p).erase q) q
        + occBelow (insert q ((S.erase p).erase q)) p
      = 2 * (occBelow S p + occBelow (S.erase p) q) := by
    rw [e1, e2, e3, e4]
    ring
  simp only [meAt]
  rw [hcfg, hexp, if_pos rfl, neg_one_pow_two_mul]

/-- The swapped ordered pair picks up the relative minus sign. -/
lemma meAt_twoStep_diag_swap {p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) : meAt S (twoStep p q q p S) = -1 := by
  have h := twoStep_swap_ann (S := S) (p := p) (q := q) (r := q) (s := p) (T := S)
  rw [h, meAt_twoStep_diag_same hp hq hpq]

/-- Support normal form: a non-zero two-body matrix element forces the removed
pair to be the complement of the inserted pair. -/
lemma twoStep_support_sdiff {a b r s : ι} {T S : Finset ι}
    (h : meAt S (twoStep a b r s T) ≠ 0) :
    (T.erase r).erase s = S \ {a, b} := by
  obtain ⟨-, -, hq, hp, hins⟩ := twoStep_support h
  exact (sdiff_pair_eq (A := (T.erase r).erase s) hins (fun hh => hp (mem_insert_of_mem hh)) hq).symm

/-- Two-body matrix elements between `Φ_S` and itself vanish unless the ordered
pair of removed orbitals matches the inserted pair. -/
lemma meAt_twoStep_diag_zero {p q r s : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hn : ¬((r = p ∧ s = q) ∨ (r = q ∧ s = p))) :
    meAt S (twoStep p q r s S) = 0 := by
  by_contra hne
  have hA := twoStep_support_sdiff hne
  obtain ⟨hrS, hsS, -, -, hins⟩ := twoStep_support hne
  have hrs : r ≠ s := by
    rintro rfl
    exact (notMem_erase r S) hsS
  have hsub1 : ({r, s} : Finset ι) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hrS
    · rw [mem_singleton] at hx
      subst hx
      exact mem_of_mem_erase hsS
  have hsub2 : ({p, q} : Finset ι) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [mem_singleton] at hx
      subst hx
      exact hq
  have hcomp : S \ {r, s} = S \ {p, q} := by
    rw [← erase_erase_eq_sdiff]
    exact hA
  have key : ∀ x : ι, x ∈ ({r, s} : Finset ι) ↔ x ∈ S ∧ x ∉ S \ {r, s} := by
    intro x
    constructor
    · intro hx
      exact ⟨hsub1 hx, fun hc => (mem_sdiff.mp hc).2 hx⟩
    · rintro ⟨hxS, hxnot⟩
      by_contra hx
      exact hxnot (mem_sdiff.mpr ⟨hxS, hx⟩)
  have key2 : ∀ x : ι, x ∈ ({p, q} : Finset ι) ↔ x ∈ S ∧ x ∉ S \ {p, q} := by
    intro x
    constructor
    · intro hx
      exact ⟨hsub2 hx, fun hc => (mem_sdiff.mp hc).2 hx⟩
    · rintro ⟨hxS, hxnot⟩
      by_contra hx
      exact hxnot (mem_sdiff.mpr ⟨hxS, hx⟩)
  have hset : ({r, s} : Finset ι) = {p, q} := by
    ext x
    rw [key x, key2 x, hcomp]
  have hr_mem : r ∈ ({p, q} : Finset ι) := hset ▸ mem_insert_self r {s}
  have hs_mem : s ∈ ({p, q} : Finset ι) := by
    rw [← hset]
    exact mem_insert_of_mem (mem_singleton_self s)
  rcases mem_insert.mp hr_mem with hrp | hrq
  · rcases mem_insert.mp hs_mem with hsp | hsq
    · exact hrs (hrp.trans hsp.symm)
    · rw [mem_singleton] at hsq
      exact hn (Or.inl ⟨hrp, hsq⟩)
  · rw [mem_singleton] at hrq
    rcases mem_insert.mp hs_mem with hsp | hsq
    · exact hn (Or.inr ⟨hrq, hsp⟩)
    · rw [mem_singleton] at hsq
      exact hrs (hrq.trans hsq.symm)

/-- Pointwise evaluation of the (ordered) two-body contribution for a fixed
pair of creation labels. -/
lemma meTwo_diag_pq (w : ι → ι → ι → ι → ℝ) {p q : ι} {S : Finset ι}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    (∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s S)) = w p q p q - w p q q p := by
  have hzero : ∀ r s, r ∉ ({p, q} : Finset ι) →
      w p q r s * meAt S (twoStep p q r s S) = 0 := by
    intro r s hr
    have hn : ¬((r = p ∧ s = q) ∨ (r = q ∧ s = p)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hr (by rw [h1]; exact mem_insert_self p {q})
      · exact hr (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self q))
    rw [meAt_twoStep_diag_zero hp hq hpq hn, mul_zero]
  have hrestrict : (∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s S))
      = ∑ r ∈ ({p, q} : Finset ι), ∑ s, w p q r s * meAt S (twoStep p q r s S) := by
    have h := Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (s₂ := Finset.univ)
      (f := fun r => ∑ s, w p q r s * meAt S (twoStep p q r s S))
      (Finset.subset_univ _) (fun r _ hr => Finset.sum_eq_zero fun s _ => hzero r s hr)
    simpa using h.symm
  rw [hrestrict, Finset.sum_pair hpq]
  have h1 : (∑ s, w p q p s * meAt S (twoStep p q p s S)) = w p q p q := by
    have hz : ∀ s ∈ (Finset.univ : Finset ι), s ≠ q →
        w p q p s * meAt S (twoStep p q p s S) = 0 := by
      intro s _ hsq
      have hn : ¬((p = p ∧ s = q) ∨ (p = q ∧ s = p)) := by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hsq h
        · exact hpq h
      rw [meAt_twoStep_diag_zero hp hq hpq hn, mul_zero]
    rw [Finset.sum_eq_single (s := (Finset.univ : Finset ι))
      (f := fun s => w p q p s * meAt S (twoStep p q p s S)) q hz
      (fun hqnot => absurd (mem_univ q) hqnot)]
    rw [meAt_twoStep_diag_same hp hq hpq, mul_one]
  have h2 : (∑ s, w p q q s * meAt S (twoStep p q q s S)) = - w p q q p := by
    have hz : ∀ s ∈ (Finset.univ : Finset ι), s ≠ p →
        w p q q s * meAt S (twoStep p q q s S) = 0 := by
      intro s _ hsp
      have hn : ¬((q = p ∧ s = q) ∨ (q = q ∧ s = p)) := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hpq h.symm
        · exact hsp h
      rw [meAt_twoStep_diag_zero hp hq hpq hn, mul_zero]
    rw [Finset.sum_eq_single (s := (Finset.univ : Finset ι))
      (f := fun s => w p q q s * meAt S (twoStep p q q s S)) p hz
      (fun hqnot => absurd (mem_univ p) hqnot)]
    rw [meAt_twoStep_diag_swap hp hq hpq]
    ring
  rw [h1, h2]
  ring

/-- The full four-fold two-body sum on the diagonal reduces to the antisymmetrized
pair integrals over occupied orbitals in increasing order. -/
lemma meTwo_diag (w : ι → ι → ι → ι → ℝ) (S : Finset ι)
    (hw : ∀ p q r s, w p q r s = w q p s r) :
    (∑ p, ∑ q, ∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s S))
      = 2 * ∑ p ∈ S, ∑ q ∈ S.filter (fun q => p < q), wbar w p q p q := by
  have hpoint : ∀ p q, (∑ r, ∑ s, w p q r s * meAt S (twoStep p q r s S))
      = if (p ∈ S ∧ q ∈ S ∧ p ≠ q) then (w p q p q - w p q q p) else 0 := by
    intro p q
    by_cases hc : p ∈ S ∧ q ∈ S ∧ p ≠ q
    · rw [if_pos hc]
      exact meTwo_diag_pq w hc.1 hc.2.1 hc.2.2
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hz : meAt S (twoStep p q r s S) = 0
      · simp [hz]
      · exfalso
        obtain ⟨hrT, hsT, hqA, hpA, hins⟩ := twoStep_support hz
        have hpS : p ∈ S := hins ▸ mem_insert_self p _
        have hqS : q ∈ S := hins ▸ mem_insert_of_mem (mem_insert_self q _)
        have hpq : p ≠ q := by
          rintro rfl
          exact hpA (mem_insert_self p _)
        exact hc ⟨hpS, hqS, hpq⟩
  simp only [hpoint]
  have hstep1 : (∑ p, ∑ q, if (p ∈ S ∧ q ∈ S ∧ p ≠ q) then
        (w p q p q - w p q q p) else 0)
      = ∑ p, (if p ∈ S then
          (∑ q, if q ∈ S then (if p = q then (0 : ℝ) else (w p q p q - w p q q p)) else 0)
          else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqS : q ∈ S
      · by_cases hpq : p = q
        · subst hpq
          rw [if_pos rfl, if_neg (by simp), if_pos hpS]
        · rw [if_neg hpq, if_pos ⟨hpS, hqS, hpq⟩, if_pos hqS]
      · rw [if_neg hqS, if_neg (fun h => hqS h.2.1)]
    · rw [if_neg hpS]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (fun h => hpS h.1)]
  rw [hstep1]
  have hstep2 : (∑ p, (if p ∈ S then
        (∑ q, if q ∈ S then (if p = q then (0 : ℝ) else (w p q p q - w p q q p)) else 0)
        else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if p = q then (0 : ℝ) else (w p q p q - w p q q p)) := by
    rw [sum_univ_ite_mem]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact sum_univ_ite_mem _ S
  rw [hstep2]
  have hsym : ∀ i j, (w i j i j - w i j j i) = (w j i j i - w j i i j) := by
    intro i j
    rw [hw j i j i, hw j i i j]
  have hoff := sum_offdiag_eq_two_mul (fun p q => w p q p q - w p q q p) S hsym
  rw [hoff]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter]
  rfl

/-- **Slater–Condon, diagonal.**  For a single determinant,
`⟨Φ_S|Ĥ|Φ_S⟩ = ∑_{i∈S} h_{ii} + ∑_{i<j∈S} ⟨ij‖ij⟩`. -/
theorem me_diag (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) (S : Finset ι)
    (hh : ∀ p q, h p q = h q p) (hw : ∀ p q r s, w p q r s = w q p s r) :
    me h w S S = (∑ i ∈ S, h i i) + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), wbar w i j i j := by
  have hone := meOne_diag h S
  have htwo := meTwo_diag w S hw
  unfold me
  rw [hone, htwo]
  ring






/-
Shared combinatorial helpers for the Slater–Condon rules of singly and doubly
excited determinants.
-/




/-- Removing the pair `{a,b}` after inserting two fresh orbitals recovers the
pair. -/
lemma insert_insert_sdiff {a b : ι} {A : Finset ι} (ha : a ∉ A) (hb : b ∉ A) :
    insert a (insert b A) \ A = ({a, b} : Finset ι) := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx, hxA⟩
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hx hxA
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, ha⟩
    · exact ⟨Or.inr (Or.inl rfl), hb⟩

/-- An element of `A` that is not in `A \ B` lies in `B`. -/
lemma mem_of_notMem_sdiff {A B : Finset ι} {x : ι} (hx : x ∈ A)
    (h : x ∉ A \ B) : x ∈ B := by
  by_contra hB
  exact h (mem_sdiff.mpr ⟨hx, hB⟩)

/-- A two-element set cannot contain three distinct elements. -/
lemma three_subset_pair {r s x y z : ι} (h1 : x ∈ ({r, s} : Finset ι))
    (h2 : y ∈ ({r, s} : Finset ι)) (h3 : z ∈ ({r, s} : Finset ι))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hsub : ({x, y, z} : Finset ι) ⊆ ({r, s} : Finset ι) := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact h1
    rcases mem_insert.mp ht with rfl | ht
    · exact h2
    · rw [mem_singleton] at ht
      subst ht
      exact h3
  have hc1 : ({x, y, z} : Finset ι).card = 3 := by
    have hx : x ∉ ({y, z} : Finset ι) := by
      rw [mem_insert, mem_singleton]
      exact fun h => h.elim hxy hxz
    have hy : y ∉ ({z} : Finset ι) := by
      rw [mem_singleton]
      exact hyz
    rw [show ({x, y, z} : Finset ι) = insert x (insert y {z}) from rfl,
      card_insert_of_notMem hx, card_insert_of_notMem hy, card_singleton]
  have hc2 : ({r, s} : Finset ι).card ≤ 2 := card_insert_le _ _
  have := Finset.card_le_card hsub
  omega

/-- A non-zero two-body element with removed pair `{r,s}` leaves the complement
of the inserted pair among the occupied orbitals. -/
lemma twoStep_leftover {a b r s : ι} {T S : Finset ι}
    (h : meAt S (twoStep a b r s T) ≠ 0) :
    ({r, s} : Finset ι) = T \ (S \ {a, b}) := by
  obtain ⟨hrT, hsT, -, -, -⟩ := twoStep_support h
  have hA : (T.erase r).erase s = S \ {a, b} := twoStep_support_sdiff h
  have hA' : (T.erase r).erase s = T \ {r, s} := erase_erase_eq_sdiff T r s
  have hsub : ({r, s} : Finset ι) ⊆ T := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrT
    · exact mem_of_mem_erase hsT
  have hthis : T \ (T \ ({r, s} : Finset ι)) = ({r, s} : Finset ι) := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxT, hc⟩
      by_contra h
      exact hc ⟨hxT, h⟩
    · intro hx
      exact ⟨hsub (by rw [mem_insert, mem_singleton]; exact hx), fun hc => hc.2 hx⟩
  rw [← hA, hA', hthis]

/-- A four-fold two-body sum with only two admissible label pairs. -/
lemma sum_rs_pair (w : ι → ι → ι → ι → ℝ) {a b r0 s0 : ι} {T S : Finset ι}
    (hrs : r0 ≠ s0)
    (h : ∀ r s, meAt S (twoStep a b r s T) ≠ 0 →
      (r = r0 ∧ s = s0) ∨ (r = s0 ∧ s = r0)) :
    (∑ r, ∑ s, w a b r s * meAt S (twoStep a b r s T))
      = w a b r0 s0 * meAt S (twoStep a b r0 s0 T)
        + w a b s0 r0 * meAt S (twoStep a b s0 r0 T) := by
  have hzero : ∀ r, r ∉ ({r0, s0} : Finset ι) →
      (∑ s, w a b r s * meAt S (twoStep a b r s T)) = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hz : meAt S (twoStep a b r s T) = 0
    · simp [hz]
    · rcases h r s hz with ⟨h1, -⟩ | ⟨h1, -⟩
      · exfalso
        rw [h1] at hr
        exact hr (mem_insert_self r0 {s0})
      · exfalso
        rw [h1] at hr
        exact hr (mem_insert_of_mem (mem_singleton_self s0))
  have hres : (∑ r, ∑ s, w a b r s * meAt S (twoStep a b r s T))
      = ∑ r ∈ ({r0, s0} : Finset ι), ∑ s, w a b r s * meAt S (twoStep a b r s T) := by
    have hh := Finset.sum_subset (s₁ := ({r0, s0} : Finset ι)) (s₂ := Finset.univ)
      (f := fun r => ∑ s, w a b r s * meAt S (twoStep a b r s T))
      (Finset.subset_univ _) (fun r _ hr => hzero r hr)
    simpa using hh.symm
  rw [hres, Finset.sum_pair hrs]
  congr 1
  · rw [Finset.sum_eq_single (s := (Finset.univ : Finset ι))
      (f := fun s => w a b r0 s * meAt S (twoStep a b r0 s T)) s0 ?_ ?_]
    · intro s _ hs
      by_cases hz : meAt S (twoStep a b r0 s T) = 0
      · simp [hz]
      · rcases h r0 s hz with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd h2 hs
        · exact absurd h1 hrs
    · intro hc
      exact absurd (mem_univ s0) hc
  · rw [Finset.sum_eq_single (s := (Finset.univ : Finset ι))
      (f := fun s => w a b s0 s * meAt S (twoStep a b s0 s T)) r0 ?_ ?_]
    · intro s _ hs
      by_cases hz : meAt S (twoStep a b s0 s T) = 0
      · simp [hz]
      · rcases h s0 s hz with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1.symm hrs
        · exact absurd h2 hs
    · intro hc
      exact absurd (mem_univ r0) hc




/-
**Slater–Condon, two substitutions**: the matrix element of `Ĥ` between `Φ_S`
and the doubly substituted determinant equals the antisymmetrized two-electron
integral `⟨pq‖rs⟩`.
-/




/-- Phase of the doubly substituted determinant `a_r† a_s† a_q a_p |Φ_S⟩`. -/
noncomputable def exc2Phase (S : Finset ι) (p q r s : ι) : ℝ :=
  (-1 : ℝ) ^ (occBelow S p + occBelow (S.erase p) q
    + occBelow ((S.erase p).erase q) s + occBelow (insert s ((S.erase p).erase q)) r)

/-- The doubly substituted determinant, with its phase. -/
lemma exc2_spec {p q r s : ι} {S : Finset ι} (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s) :
    exc2 S p q r s
      = some (insert r (insert s ((S.erase p).erase q)), exc2Phase S p q r s) := by
  have hq' : q ∈ S.erase p := mem_erase.mpr ⟨Ne.symm hpq, hq⟩
  have hsY : s ∉ (S.erase p).erase q := fun h => hs (mem_of_mem_erase (mem_of_mem_erase h))
  have hrY : r ∉ insert s ((S.erase p).erase q) := by
    intro h
    rcases mem_insert.mp h with h' | h
    · exact hrs h'
    · exact hr (mem_of_mem_erase (mem_of_mem_erase h))
  exact twoStep_spec hp hq' hsY hrY

/-- Two-body matrix elements between `Φ_S` and a doubly substituted determinant
vanish unless the removed pair and the inserted pair agree. -/
lemma meAt_twoStep_zero_of_three {a b r s x y z : ι} {T S : Finset ι}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxT : x ∈ T) (hxX : x ∉ S \ {a, b})
    (hyT : y ∈ T) (hyX : y ∉ S \ {a, b})
    (hzT : z ∈ T) (hzX : z ∉ S \ {a, b}) :
    meAt S (twoStep a b r s T) = 0 := by
  by_contra hne
  have hleft := twoStep_leftover hne
  have hx : x ∈ ({r, s} : Finset ι) := by
    rw [hleft]; exact mem_sdiff.mpr ⟨hxT, hxX⟩
  have hy : y ∈ ({r, s} : Finset ι) := by
    rw [hleft]; exact mem_sdiff.mpr ⟨hyT, hyX⟩
  have hz : z ∈ ({r, s} : Finset ι) := by
    rw [hleft]; exact mem_sdiff.mpr ⟨hzT, hzX⟩
  exact three_subset_pair hx hy hz hxy hxz hyz

/-- The one-electron part never couples `Φ_S` with a doubly substituted
determinant. -/
lemma meOne_twoSubst (h : ι → ι → ℝ) {S T : Finset ι} (hcard : 2 ≤ (S \ T).card) :
    (∑ a, ∑ b, h a b * meAt S (oneStep a b T)) = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hz : meAt S (oneStep a b T) = 0
  · simp [hz]
  · exfalso
    obtain ⟨-, -, hins⟩ := oneStep_support hz
    have h1 : (S \ T).card ≤ 1 := sdiff_card_le_one hins
    omega

/-- The reverse two-body matrix element equals the excitation phase. -/
lemma meAt_twoStep_back {p q r s : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s) :
    meAt S (twoStep p q r s (insert r (insert s ((S.erase p).erase q))))
      = exc2Phase S p q r s := by
  set Y : Finset ι := (S.erase p).erase q with hY
  set T : Finset ι := insert r (insert s Y) with hT
  have hsY : s ∉ Y := fun h => hs (mem_of_mem_erase (mem_of_mem_erase h))
  have hrY : r ∉ insert s Y := by
    intro h
    rcases mem_insert.mp h with h' | h
    · exact hrs h'
    · exact hr (mem_of_mem_erase (mem_of_mem_erase h))
  have hTr : T.erase r = insert s Y := Finset.erase_insert hrY
  have hTrs : (T.erase r).erase s = Y := by rw [hTr, Finset.erase_insert hsY]
  have hqY : q ∉ Y := by
    rw [hY]; exact notMem_erase q _
  have hpY : p ∉ Y := by
    rw [hY]; exact fun h => (notMem_erase p S) (Finset.erase_subset q (S.erase p) h)
  have hrT : r ∈ T := by rw [hT]; exact mem_insert_self r _
  have hsT : s ∈ T.erase r := by
    rw [hTr]; exact mem_insert_self s Y
  have hpq' : p ∉ insert q Y := fun h => (mem_insert.mp h).elim (fun h' => hpq h') hpY
  have hspec : twoStep p q r s T =
      some (insert p (insert q Y),
        (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s + occBelow Y q
          + occBelow (insert q Y) p)) := by
    have h := twoStep_spec (T := T) (p := p) (q := q) (r := r) (s := s) hrT hsT
      (by rw [hTrs]; exact hqY) (by rw [hTrs]; exact hpq')
    rw [hTrs] at h
    exact h
  -- the two exponents agree
  have e1 : occBelow T r = occBelow Y r + (if s < r then 1 else 0) := by
    rw [hT, occBelow_insert_of_notMem hrY, occBelow_insert_of_notMem hsY]
    simp
  have e2 : occBelow (T.erase r) s = occBelow Y s := by
    rw [hTr, occBelow_insert_of_notMem hsY]
    simp
  have e3 : occBelow Y q = occBelow (S.erase p) q := by
    rw [hY]; exact occBelow_erase_self _ _
  have e4a : occBelow (insert q Y) p = occBelow Y p + (if q < p then 1 else 0) :=
    occBelow_insert_of_notMem hqY
  have e4b : occBelow Y p + (if q < p then 1 else 0) = occBelow S p := by
    rw [hY, occBelow_erase_add (mem_erase.mpr ⟨Ne.symm hpq, hq⟩), occBelow_erase_self]
  have e4 : occBelow (insert q Y) p = occBelow S p := by
    rw [e4a, e4b]
  have hE : occBelow T r + occBelow (T.erase r) s + occBelow Y q + occBelow (insert q Y) p
      = occBelow S p + occBelow (S.erase p) q + occBelow Y s + occBelow (insert s Y) r := by
    rw [e1, e2, e3, e4, occBelow_insert_of_notMem hsY]
    ring
  have hcfg : insert p (insert q Y) = S := by
    have h1 : insert q Y = S.erase p := by
      rw [hY]
      exact insert_erase (mem_erase.mpr ⟨Ne.symm hpq, hq⟩)
    rw [h1]
    exact insert_erase hp
  rw [hspec]
  have hexp : (-1 : ℝ) ^ (occBelow T r + occBelow (T.erase r) s + occBelow Y q
      + occBelow (insert q Y) p) = exc2Phase S p q r s := by
    unfold exc2Phase
    rw [hE]
  rw [hexp]
  simp [meAt, hcfg]

/-- The pair-swapped reverse matrix element picks up a minus sign. -/
lemma meAt_twoStep_back_swap {p q r s : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s) :
    meAt S (twoStep p q s r (insert r (insert s ((S.erase p).erase q))))
      = - exc2Phase S p q r s := by
  have h := twoStep_swap_ann (S := S)
    (p := p) (q := q) (r := r) (s := s)
    (T := insert r (insert s ((S.erase p).erase q)))
  rw [meAt_twoStep_back hp hq hpq hr hs hrs] at h
  linarith






/-
**Slater–Condon, two substitutions**: assembling the one- and two-electron
parts into the full matrix element `⟨Φ|Ĥ|Φ_pq^rs⟩ = ⟨pq‖rs⟩`.
-/




lemma sdiff_insert_of_notMem {S A : Finset ι} {a : ι} (ha : a ∉ S) :
    S \ insert a A = S \ A := by
  ext x
  rw [mem_sdiff, mem_insert, mem_sdiff]
  constructor
  · rintro ⟨hxS, hx⟩
    exact ⟨hxS, fun hxA => hx (Or.inr hxA)⟩
  · rintro ⟨hxS, hxA⟩
    exact ⟨hxS, fun h => h.elim (fun h' => ha (h' ▸ hxS)) hxA⟩

/-- Collapsing a double sum supported on the two ordered pairs `(p,q)`, `(q,p)`. -/
lemma sum_pair_collapse (X : ℝ) {p q : ι} (hpq : p ≠ q) :
    (∑ a, ∑ b, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then X else 0)) = X + X := by
  have hsub : (∑ a ∈ ({p, q} : Finset ι),
        ∑ b, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then X else 0))
      = ∑ a, ∑ b, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then X else 0) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hx (mem_insert_self x {q})
    · exact hx (mem_insert_of_mem (mem_singleton_self x))
  have hpq' : p ∉ ({q} : Finset ι) := by simp [hpq]
  have hstep : (∑ a ∈ ({p, q} : Finset ι),
        ∑ b, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then X else 0))
      = (∑ b, (if (p = p ∧ b = q) ∨ (p = q ∧ b = p) then X else 0))
        + ∑ b, (if (q = p ∧ b = q) ∨ (q = q ∧ b = p) then X else 0) := by
    rw [show ({p, q} : Finset ι) = insert p {q} from rfl]
    rw [Finset.sum_insert hpq', Finset.sum_singleton]
  rw [← hsub, hstep]
  have h1 : (∑ b, (if (p = p ∧ b = q) ∨ (p = q ∧ b = p) then X else 0)) = X := by
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun b => if (p = p ∧ b = q) ∨ (p = q ∧ b = p) then X else 0) q]
    · simp
    · intro b _ hb
      rw [if_neg]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hb h
      · exact hpq h
    · intro h; exact absurd (mem_univ q) h
  have h2 : (∑ b, (if (q = p ∧ b = q) ∨ (q = q ∧ b = p) then X else 0)) = X := by
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun b => if (q = p ∧ b = q) ∨ (q = q ∧ b = p) then X else 0) p]
    · simp
    · intro b _ hb
      rw [if_neg]
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hpq h.symm
      · exact hb h
    · intro h; exact absurd (mem_univ p) h
  rw [h1, h2]

/-- Reverse matrix element for the creation-swapped pair. -/
lemma meAt_twoStep_back_qp {p q r s : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s) :
    meAt S (twoStep q p r s (insert r (insert s ((S.erase p).erase q))))
      = - exc2Phase S p q r s := by
  have h := twoStep_swap_cre (S := S) (p := p) (q := q) (r := r) (s := s)
    (T := insert r (insert s ((S.erase p).erase q)))
  rw [meAt_twoStep_back hp hq hpq hr hs hrs] at h
  linarith

/-- Reverse matrix element for the pair that is swapped on both sides. -/
lemma meAt_twoStep_back_qp_swap {p q r s : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s) :
    meAt S (twoStep q p s r (insert r (insert s ((S.erase p).erase q))))
      = exc2Phase S p q r s := by
  have h1 := twoStep_swap_cre (S := S) (p := p) (q := q) (r := s) (s := r)
    (T := insert r (insert s ((S.erase p).erase q)))
  rw [meAt_twoStep_back_swap hp hq hpq hr hs hrs] at h1
  linarith

/-- The two-electron part of the matrix element with a doubly substituted
determinant. -/
theorem meTwo_twoSubst (w : ι → ι → ι → ι → ℝ) {p q r s : ι} {S : Finset ι}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s)
    (hw : ∀ a b c d, w a b c d = w b a d c) :
    (∑ a, ∑ b, ∑ rr, ∑ ss,
        w a b rr ss * meAt S (twoStep a b rr ss (insert r (insert s ((S.erase p).erase q)))))
      = 2 * (exc2Phase S p q r s * wbar w p q r s) := by
  set Y : Finset ι := (S.erase p).erase q with hY
  set T : Finset ι := insert r (insert s Y) with hT
  have hY' : Y = S \ {p, q} := by rw [hY]; exact erase_erase_eq_sdiff S p q
  have hTX : T \ (S \ {p, q}) = ({r, s} : Finset ι) := by
    rw [hT, hY']
    exact insert_insert_sdiff (fun h => hr (mem_sdiff.mp h).1) (fun h => hs (mem_sdiff.mp h).1)
  have hTXqp : T \ (S \ ({q, p} : Finset ι)) = ({r, s} : Finset ι) := by
    have hpq' : ({q, p} : Finset ι) = {p, q} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rw [hpq', hTX]
  -- the two contributing ordered pairs
  have hGpq : (∑ rr, ∑ ss, w p q rr ss * meAt S (twoStep p q rr ss T))
      = exc2Phase S p q r s * wbar w p q r s := by
    have h : ∀ rr ss, meAt S (twoStep p q rr ss T) ≠ 0 →
        (rr = r ∧ ss = s) ∨ (rr = s ∧ ss = r) := by
      intro rr ss hz
      have hmem := twoStep_leftover hz
      rw [hTX] at hmem
      obtain ⟨-, hssT, -, -, -⟩ := twoStep_support hz
      have hne : rr ≠ ss := by
        intro h
        rw [h] at hssT
        exact (notMem_erase ss T) hssT
      have hrr : rr ∈ ({r, s} : Finset ι) := hmem ▸ mem_insert_self rr {ss}
      have hss : ss ∈ ({r, s} : Finset ι) := hmem ▸ mem_insert_of_mem (mem_singleton_self ss)
      rw [mem_insert, mem_singleton] at hrr hss
      rcases hrr with rfl | rfl <;> rcases hss with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    rw [sum_rs_pair (S := S) (T := T) (a := p) (b := q) (r0 := r) (s0 := s) w hrs h,
      meAt_twoStep_back hp hq hpq hr hs hrs,
      meAt_twoStep_back_swap hp hq hpq hr hs hrs, wbar]
    ring
  have hGqp : (∑ rr, ∑ ss, w q p rr ss * meAt S (twoStep q p rr ss T))
      = exc2Phase S p q r s * wbar w p q r s := by
    have h : ∀ rr ss, meAt S (twoStep q p rr ss T) ≠ 0 →
        (rr = r ∧ ss = s) ∨ (rr = s ∧ ss = r) := by
      intro rr ss hz
      have hmem := twoStep_leftover hz
      rw [hTXqp] at hmem
      obtain ⟨-, hssT, -, -, -⟩ := twoStep_support hz
      have hne : rr ≠ ss := by
        intro h
        rw [h] at hssT
        exact (notMem_erase ss T) hssT
      have hrr : rr ∈ ({r, s} : Finset ι) := hmem ▸ mem_insert_self rr {ss}
      have hss : ss ∈ ({r, s} : Finset ι) := hmem ▸ mem_insert_of_mem (mem_singleton_self ss)
      rw [mem_insert, mem_singleton] at hrr hss
      rcases hrr with rfl | rfl <;> rcases hss with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    rw [sum_rs_pair (S := S) (T := T) (a := q) (b := p) (r0 := r) (s0 := s) w hrs h,
      meAt_twoStep_back_qp hp hq hpq hr hs hrs,
      meAt_twoStep_back_qp_swap hp hq hpq hr hs hrs, wbar]
    rw [hw q p s r, hw q p r s]
    ring
  -- all other ordered pairs contribute nothing
  have hG : ∀ a b, (∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T))
      = if (a = p ∧ b = q) ∨ (a = q ∧ b = p)
        then exc2Phase S p q r s * wbar w p q r s else 0 := by
    intro a b
    by_cases hc : (a = p ∧ b = q) ∨ (a = q ∧ b = p)
    · rw [if_pos hc]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hGpq
      · exact hGqp
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun rr _ => Finset.sum_eq_zero fun ss _ => ?_
      by_cases hz : meAt S (twoStep a b rr ss T) = 0
      · simp [hz]
      · exfalso
        obtain ⟨-, -, -, hab', hins⟩ := twoStep_support hz
        have haS : a ∈ S := hins ▸ mem_insert_self a _
        have hbS : b ∈ S := hins ▸ mem_insert_of_mem (mem_insert_self b _)
        have hab : a ≠ b := fun h => hab' (by rw [h]; exact mem_insert_self b _)
        have key : ∃ e, e ∈ ({a, b} : Finset ι) ∧ e ∉ ({p, q} : Finset ι) := by
          by_cases ha : a ∈ ({p, q} : Finset ι)
          · by_cases hb : b ∈ ({p, q} : Finset ι)
            · exfalso
              rw [mem_insert, mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact hab rfl
              · exact hc (Or.inl ⟨rfl, rfl⟩)
              · exact hc (Or.inr ⟨rfl, rfl⟩)
              · exact hab rfl
            · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), hb⟩
          · exact ⟨a, mem_insert_self a {b}, ha⟩
        obtain ⟨e, heab, heX⟩ := key
        have heS : e ∈ S := by
          rw [mem_insert, mem_singleton] at heab
          rcases heab with rfl | rfl
          · exact haS
          · exact hbS
        have hep : e ≠ p := fun h => heX (h ▸ mem_insert_self p {q})
        have heq : e ≠ q := fun h => heX (by rw [h]; exact mem_insert_of_mem (mem_singleton_self q))
        have heY : e ∈ Y := by
          rw [hY]
          exact mem_erase.mpr ⟨heq, mem_erase.mpr ⟨hep, heS⟩⟩
        have heT : e ∈ T := by rw [hT]; exact mem_insert_of_mem (mem_insert_of_mem heY)
        have heX' : e ∉ S \ {a, b} := fun h => (mem_sdiff.mp h).2 heab
        have hrT : r ∈ T := by rw [hT]; exact mem_insert_self r _
        have hsT : s ∈ T := by rw [hT]; exact mem_insert_of_mem (mem_insert_self s Y)
        have hrX : r ∉ S \ {a, b} := fun h => hr (mem_sdiff.mp h).1
        have hsX : s ∉ S \ {a, b} := fun h => hs (mem_sdiff.mp h).1
        have her : e ≠ r := fun h => hr (h ▸ heS)
        have hes : e ≠ s := fun h => hs (h ▸ heS)
        exact hz (meAt_twoStep_zero_of_three her hes hrs heT heX' hrT hrX hsT hsX)
  calc (∑ a, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T))
      = ∑ a, ∑ b, (if (a = p ∧ b = q) ∨ (a = q ∧ b = p)
          then exc2Phase S p q r s * wbar w p q r s else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hG a b
    _ = exc2Phase S p q r s * wbar w p q r s + exc2Phase S p q r s * wbar w p q r s :=
        sum_pair_collapse _ hpq
    _ = 2 * (exc2Phase S p q r s * wbar w p q r s) := by ring





/-
**Slater–Condon, two substitutions**: the full matrix element equals the
antisymmetrized two-electron integral `⟨pq‖rs⟩`.
-/




/-- Phase squares to one. -/
lemma exc2Phase_sq {p q r s : ι} {S : Finset ι} :
    exc2Phase S p q r s * exc2Phase S p q r s = 1 := by
  set Y : Finset ι := (S.erase p).erase q with hY
  have hexp : exc2Phase S p q r s
      = (-1 : ℝ) ^ (occBelow S p + occBelow (S.erase p) q + occBelow Y s
          + occBelow (insert s Y) r) := by
    unfold exc2Phase
    rw [← hY]
  rw [hexp, ← pow_add]
  have h2 : occBelow S p + occBelow (S.erase p) q + occBelow Y s + occBelow (insert s Y) r
      + (occBelow S p + occBelow (S.erase p) q + occBelow Y s + occBelow (insert s Y) r)
      = 2 * (occBelow S p + occBelow (S.erase p) q + occBelow Y s
        + occBelow (insert s Y) r) := by ring
  rw [h2, neg_one_pow_two_mul]

/-- **Slater–Condon rule for two substitutions.** -/
theorem me_twoSubst (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) {p q r s : ι} {S : Finset ι}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (hr : r ∉ S) (hs : s ∉ S) (hrs : r ≠ s)
    (hh : ∀ a b, h a b = h b a) (hw : ∀ a b c d, w a b c d = w b a d c) :
    mePhased h w S (exc2 S p q r s) = wbar w p q r s := by
  set Y : Finset ι := (S.erase p).erase q with hY
  set T : Finset ι := insert r (insert s Y) with hT
  have hY' : Y = S \ {p, q} := by rw [hY]; exact erase_erase_eq_sdiff S p q
  have hspec : exc2 S p q r s = some (T, exc2Phase S p q r s) := by
    have h := exc2_spec hpq hp hq hr hs hrs
    rw [hT]
    exact h
  have hST : S \ T = ({p, q} : Finset ι) := by
    have hstep : S \ T = S \ Y := by
      rw [hT, sdiff_insert_of_notMem (A := insert s Y) hr,
        sdiff_insert_of_notMem (A := Y) hs]
    rw [hstep, hY', Finset.sdiff_sdiff_eq_self]
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hcard : (S \ T).card = 2 := by rw [hST]; exact Finset.card_pair hpq
  have hone := meOne_twoSubst h (T := T) (le_of_eq hcard.symm)
  have htwo := meTwo_twoSubst w hp hq hpq hr hs hrs hw
  have hme : me h w S T = (∑ a, ∑ b, h a b * meAt S (oneStep a b T))
      + (1 / 2) * ∑ a, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T) := rfl
  rw [hspec]
  simp only [mePhased]
  rw [hme, hone, htwo]
  have key : exc2Phase S p q r s
      * (0 + 1 / 2 * (2 * (exc2Phase S p q r s * wbar w p q r s))) = wbar w p q r s := by
    have hsq := exc2Phase_sq (S := S) (p := p) (q := q) (r := r) (s := s)
    calc exc2Phase S p q r s * (0 + 1 / 2 * (2 * (exc2Phase S p q r s * wbar w p q r s)))
        = (exc2Phase S p q r s * exc2Phase S p q r s) * wbar w p q r s := by ring
      _ = 1 * wbar w p q r s := by rw [hsq]
      _ = wbar w p q r s := by ring
  exact key





/-
**Slater–Condon, one substitution**: the matrix element of `Ĥ` between `Φ_S`
and the singly substituted determinant `Φ_p^q` is `h_pq + ∑_j ⟨pj‖qj⟩`.
-/




/-- Phase of the singly substituted determinant `a_q† a_p |Φ_S⟩`. -/
noncomputable def exc1Phase (S : Finset ι) (p q : ι) : ℝ :=
  (-1 : ℝ) ^ (occBelow S p + occBelow (S.erase p) q)

lemma exc1_spec {p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S) :
    exc1 S p q = some (insert q (S.erase p), exc1Phase S p q) := by
  have hq' : q ∉ S.erase p := fun h => hq (mem_of_mem_erase h)
  have h := oneStep_spec (p := q) (q := p) (T := S) hp hq'
  unfold exc1 exc1Phase
  exact h

/-- Creating and annihilating the same occupied orbital is the identity. -/
lemma twoStep_annPair_self {p j q : ι} {T : Finset ι} (hj : j ∈ T) (hq : q ∈ T)
    (hjq : j ≠ q) (hp : p ∉ T.erase q) (hpj : p ≠ j) :
    twoStep p j q j T = oneStep p q T := by
  have hq' : j ∈ T.erase q := mem_erase.mpr ⟨hjq, hj⟩
  have hp' : p ∉ (T.erase q).erase j := fun h => hp (Finset.erase_subset j (T.erase q) h)
  have hj' : j ∉ (T.erase q).erase j := notMem_erase j (T.erase q)
  have hins : insert j ((T.erase q).erase j) = T.erase q := Finset.insert_erase hq'
  have hocc : occBelow ((T.erase q).erase j) j = occBelow (T.erase q) j :=
    occBelow_erase_self (T.erase q) j
  simp only [oneStep, twoStep, annAt_mem hq, annAt_mem hq', creAt_notMem hj', creAt_notMem hp,
    hins, hocc, Option.some.injEq]
  rw [← pow_add, ← pow_add, ← pow_add]
  have h2 : occBelow T q + occBelow (T.erase q) j + occBelow (T.erase q) j
        + occBelow (T.erase q) p
      = occBelow T q + occBelow (T.erase q) p + 2 * occBelow (T.erase q) j := by ring
  rw [h2, pow_add, neg_one_pow_two_mul, mul_one, ← pow_add]

/-- The one-body matrix element with a singly substituted determinant. -/
lemma meAt_oneStep_pq {p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S) :
    meAt S (oneStep p q (insert q (S.erase p))) = exc1Phase S p q := by
  have hqSp : q ∉ S.erase p := fun h => hq (mem_of_mem_erase h)
  have hTq : (insert q (S.erase p)).erase q = S.erase p := Finset.erase_insert hqSp
  have hqT : q ∈ insert q (S.erase p) := mem_insert_self q _
  have hp' : p ∉ (insert q (S.erase p)).erase q := by
    rw [hTq]; exact notMem_erase p S
  rw [oneStep_spec hqT hp', hTq, insert_erase hp]
  unfold exc1Phase
  simp only [meAt]
  rw [occBelow_insert_of_notMem hqSp, occBelow_erase_self]
  simp [Nat.add_comm]

lemma meAt_twoStep_pj_qj {p j q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S)
    (hj : j ∈ S.erase p) (hjq : j ≠ q) :
    meAt S (twoStep p j q j (insert q (S.erase p))) = exc1Phase S p q := by
  have hqSp : q ∉ S.erase p := fun h => hq (mem_of_mem_erase h)
  have hjS : j ∈ S := mem_of_mem_erase hj
  have hjp : j ≠ p := fun h => (notMem_erase p S) (h ▸ hj)
  have hpj : p ≠ j := fun h => (notMem_erase p S) (h ▸ hj)
  have hjT : j ∈ insert q (S.erase p) := mem_insert_of_mem hj
  have hqT : q ∈ insert q (S.erase p) := mem_insert_self q _
  have hp' : p ∉ (insert q (S.erase p)).erase q := by
    rw [Finset.erase_insert hqSp]; exact notMem_erase p S
  rw [twoStep_annPair_self hjT hqT hjq hp' hpj]
  exact meAt_oneStep_pq hp hq

lemma meAt_twoStep_pj_jq {p j q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S)
    (hj : j ∈ S.erase p) (hjq : j ≠ q) :
    meAt S (twoStep p j j q (insert q (S.erase p))) = - exc1Phase S p q := by
  have h := twoStep_swap_ann (S := S) (p := p) (q := j) (r := q) (s := j)
    (T := insert q (S.erase p))
  rw [meAt_twoStep_pj_qj hp hq hj hjq] at h
  linarith

lemma meAt_twoStep_jp_qj {p j q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S)
    (hj : j ∈ S.erase p) (hjq : j ≠ q) :
    meAt S (twoStep j p q j (insert q (S.erase p))) = - exc1Phase S p q := by
  have h := twoStep_swap_cre (S) (p := p) (q := j) (r := q) (s := j)
    (T := insert q (S.erase p))
  rw [meAt_twoStep_pj_qj hp hq hj hjq] at h
  linarith

lemma meAt_twoStep_jp_jq {p j q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S)
    (hj : j ∈ S.erase p) (hjq : j ≠ q) :
    meAt S (twoStep j p j q (insert q (S.erase p))) = exc1Phase S p q := by
  have h := twoStep_swap_cre (S) (p := p) (q := j) (r := j) (s := q)
    (T := insert q (S.erase p))
  rw [meAt_twoStep_pj_jq hp hq hj hjq] at h
  linarith




/-
**Slater–Condon, one substitution**: assembling the one- and two-electron
parts into `⟨Φ|Ĥ|Φ_p^q⟩ = h_pq + ∑_j ⟨pj‖qj⟩`.
-/




lemma exc1Phase_sq {p q : ι} {S : Finset ι} :
    exc1Phase S p q * exc1Phase S p q = 1 := by
  unfold exc1Phase
  rw [← pow_add]
  have h2 : occBelow S p + occBelow (S.erase p) q + (occBelow S p + occBelow (S.erase p) q)
      = 2 * (occBelow S p + occBelow (S.erase p) q) := by ring
  rw [h2, neg_one_pow_two_mul]

/-- A double sum supported on a single ordered pair. -/
lemma sum_single_pair (X : ℝ) {p q : ι} :
    (∑ a, ∑ b, (if a = p ∧ b = q then X else 0)) = X := by
  have hsub : (∑ a ∈ ({p} : Finset ι), ∑ b, (if a = p ∧ b = q then X else 0))
      = ∑ a, ∑ b, (if a = p ∧ b = q then X else 0) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro ⟨rfl, -⟩
    exact hx (mem_singleton_self x)
  rw [← hsub, Finset.sum_singleton]
  rw [Finset.sum_eq_single (s := Finset.univ)
    (f := fun b => if (p = p ∧ b = q) then X else 0) q]
  · simp
  · intro b _ hb
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hb h
  · intro h; exact absurd (mem_univ q) h

/-- Inserting back a pair that was removed from `T` restores `T`. -/
lemma insert_insert_erase_erase {a b : ι} {T : Finset ι} (hba : b ∈ T.erase a)
    (ha : a ∈ T) :
    insert a (insert b ((T.erase a).erase b)) = T := by
  rw [Finset.insert_erase hba, Finset.insert_erase ha]

lemma meAt_twoStep_aq_aq_zero {a q : ι} {S T : Finset ι} (ha : a ∈ T) (hq : q ∈ T)
    (haq : a ≠ q) (hTS : T ≠ S) : meAt S (twoStep a q a q T) = 0 := by
  have hq' : q ∈ T.erase a := mem_erase.mpr ⟨haq.symm, hq⟩
  have hq'' : q ∉ (T.erase a).erase q := notMem_erase q _
  have ha' : a ∉ insert q ((T.erase a).erase q) := by
    intro h
    rcases mem_insert.mp h with h' | h'
    · exact haq h'
    · exact (notMem_erase a T) (Finset.erase_subset q (T.erase a) h')
  rw [twoStep_spec ha hq' hq'' ha']
  have hins : insert a (insert q ((T.erase a).erase q)) = T := insert_insert_erase_erase hq' ha
  simp only [meAt, hins]
  rw [if_neg hTS]

lemma meAt_twoStep_aq_qa_zero {a q : ι} {S T : Finset ι} (ha : a ∈ T) (hq : q ∈ T)
    (haq : a ≠ q) (hTS : T ≠ S) : meAt S (twoStep a q q a T) = 0 := by
  have ha' : a ∈ T.erase q := mem_erase.mpr ⟨haq, ha⟩
  have ha'' : q ∉ (T.erase q).erase a := fun h => (notMem_erase q T) (Finset.erase_subset a (T.erase q) h)
  have ha3 : a ∉ insert q ((T.erase q).erase a) := by
    intro h
    rcases mem_insert.mp h with h' | h'
    · exact haq h'
    · exact (notMem_erase a (T.erase q)) h'
  rw [twoStep_spec (p := a) (q := q) (r := q) (s := a) hq ha' ha'' ha3]
  have hqT : q ∈ T.erase a := mem_erase.mpr ⟨haq.symm, hq⟩
  have hins : insert a (insert q ((T.erase q).erase a)) = T := by
    have hY : (T.erase q).erase a = (T.erase a).erase q := by
      rw [erase_erase_eq_sdiff T q a, erase_erase_eq_sdiff T a q, pair_comm]
    rw [hY, Finset.insert_erase hqT, Finset.insert_erase ha]
  rw [hins]
  simp only [meAt]
  rw [if_neg hTS]

lemma meAt_oneStep_eq {a b p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S) :
    meAt S (oneStep a b (insert q (S.erase p)))
      = if a = p ∧ b = q then exc1Phase S p q else 0 := by
  have hqSp : q ∉ S.erase p := fun h => hq (mem_of_mem_erase h)
  have hqT : q ∈ insert q (S.erase p) := mem_insert_self q _
  have hTq : (insert q (S.erase p)).erase q = S.erase p := Finset.erase_insert hqSp
  by_cases hc : a = p ∧ b = q
  · rw [if_pos hc]
    rcases hc with ⟨rfl, rfl⟩
    exact meAt_oneStep_pq hp hq
  · rw [if_neg hc]
    by_cases hz : meAt S (oneStep a b (insert q (S.erase p))) = 0
    · exact hz
    · exfalso
      obtain ⟨hbT, ha', hins⟩ := oneStep_support hz
      have hbq : b = q := by
        by_contra hb
        have hqmem : q ∈ (insert q (S.erase p)).erase b :=
          mem_erase.mpr ⟨fun he => hb he.symm, hqT⟩
        exact hq (hins ▸ mem_insert_of_mem hqmem)
      subst hbq
      have haS : a ∈ S := hins ▸ mem_insert_self a _
      have haSp : a ∉ S.erase p := by rw [← hTq]; exact ha'
      have ham : a ∈ insert p (S.erase p) := by rw [insert_erase hp]; exact haS
      rcases mem_insert.mp ham with h' | h'
      · exact hc ⟨h', rfl⟩
      · exact absurd h' haSp

/-- The one-electron part with a singly substituted determinant. -/
theorem meOne_oneSubst (h : ι → ι → ℝ) {p q : ι} {S : Finset ι} (hp : p ∈ S) (hq : q ∉ S) :
    (∑ a, ∑ b, h a b * meAt S (oneStep a b (insert q (S.erase p))))
      = h p q * exc1Phase S p q := by
  calc (∑ a, ∑ b, h a b * meAt S (oneStep a b (insert q (S.erase p))))
      = ∑ a, ∑ b, (if a = p ∧ b = q then h p q * exc1Phase S p q else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [meAt_oneStep_eq hp hq]
        by_cases hc : a = p ∧ b = q
        · rcases hc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        · rw [if_neg hc, if_neg hc]; ring
    _ = h p q * exc1Phase S p q := sum_single_pair _






/-
**Slater–Condon, one substitution**: the two-electron part and the assembled
matrix element `⟨Φ|Ĥ|Φ_p^q⟩ = h_pq + ∑_j ⟨pj‖qj⟩`.
-/




/-- A double sum whose support is a known two-element leftover set. -/
lemma sum_rs_pair_of_leftover (w : ι → ι → ι → ι → ℝ) {a b q j : ι} {S T : Finset ι}
    (hqj : q ≠ j) (hleft : T \ (S \ {a, b}) = ({q, j} : Finset ι)) :
    (∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T))
      = w a b q j * meAt S (twoStep a b q j T) + w a b j q * meAt S (twoStep a b j q T) := by
  have h : ∀ rr ss, meAt S (twoStep a b rr ss T) ≠ 0 →
      (rr = q ∧ ss = j) ∨ (rr = j ∧ ss = q) := by
    intro rr ss hz
    have hmem := twoStep_leftover hz
    rw [hleft] at hmem
    obtain ⟨-, hssT, -, -, -⟩ := twoStep_support hz
    have hne : rr ≠ ss := by
      intro h
      rw [h] at hssT
      exact (notMem_erase ss T) hssT
    have hrr : rr ∈ ({q, j} : Finset ι) := hmem ▸ mem_insert_self rr {ss}
    have hss : ss ∈ ({q, j} : Finset ι) := hmem ▸ mem_insert_of_mem (mem_singleton_self ss)
    rw [mem_insert, mem_singleton] at hrr hss
    rcases hrr with rfl | rfl <;> rcases hss with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  exact sum_rs_pair (S := S) (T := T) (a := a) (b := b) (r0 := q) (s0 := j) w hqj h

/-- The leftover of the pair `(p,j)` is `{q,j}`. -/
lemma leftover_pj {p j q : ι} {S : Finset ι} (hj : j ∈ S.erase p) (hq : q ∉ S) :
    insert q (S.erase p) \ (S \ {p, j}) = ({q, j} : Finset ι) := by
  have hqj : q ∉ insert j ((S.erase p).erase j) := by
    intro h
    rcases mem_insert.mp h with h' | h'
    · exact hq (h' ▸ mem_of_mem_erase hj)
    · exact hq (mem_of_mem_erase (mem_of_mem_erase h'))
  have hX : S \ ({p, j} : Finset ι) = (S.erase p).erase j := (erase_erase_eq_sdiff S p j).symm
  rw [hX]
  nth_rewrite 1 [show S.erase p = insert j ((S.erase p).erase j) from (Finset.insert_erase hj).symm]
  exact insert_insert_sdiff (A := (S.erase p).erase j) (a := q) (b := j)
    (fun h => hqj (mem_insert_of_mem h)) (notMem_erase j (S.erase p))

/-- Splitting a sum at a member. -/
lemma sum_erase_add' {A : Finset ι} (f : ι → ℝ) {p : ι} (h : p ∈ A) :
    (∑ a ∈ A, f a) = f p + ∑ a ∈ A.erase p, f a := by
  conv_lhs => rw [← Finset.insert_erase h (a := p)]
  rw [Finset.sum_insert (Finset.notMem_erase p A)]

/-- The leftover of the pair `(j,p)` is `{q,j}`. -/
lemma leftover_jp {p j q : ι} {S : Finset ι} (hj : j ∈ S.erase p) (hq : q ∉ S) :
    insert q (S.erase p) \ (S \ {j, p}) = ({q, j} : Finset ι) := by
  rw [pair_comm]
  exact leftover_pj hj hq

/-- The two-electron part with a singly substituted determinant. -/
theorem meTwo_oneSubst (w : ι → ι → ι → ι → ℝ) {p q : ι} {S : Finset ι}
    (hp : p ∈ S) (hq : q ∉ S) (hw : ∀ a b c d, w a b c d = w b a d c) :
    (∑ a, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss (insert q (S.erase p))))
      = 2 * ∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j) := by
  set T : Finset ι := insert q (S.erase p) with hT
  have hqT : q ∈ T := by rw [hT]; exact mem_insert_self q _
  -- (iii) no contribution with `a ∉ S`
  have hzeroa : ∀ a, a ∉ S →
      (∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T)) = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun rr _ =>
      Finset.sum_eq_zero fun ss _ => ?_
    by_cases hz : meAt S (twoStep a b rr ss T) = 0
    · simp [hz]
    · exfalso
      obtain ⟨-, -, -, -, hins⟩ := twoStep_support hz
      exact ha (hins ▸ mem_insert_self a _)
  -- (i) the pair `(p,j)`
  have hinner_p : ∀ j ∈ S.erase p,
      (∑ rr, ∑ ss, w p j rr ss * meAt S (twoStep p j rr ss T))
        = exc1Phase S p q * wbar w p j q j := by
    intro j hj
    have hjq : j ≠ q := fun h => hq (h ▸ mem_of_mem_erase hj)
    rw [hT]
    rw [sum_rs_pair_of_leftover (S := S) (T := insert q (S.erase p)) (a := p) (b := j)
      (q := q) (j := j) w hjq.symm (leftover_pj hj hq),
      meAt_twoStep_pj_qj hp hq hj hjq, meAt_twoStep_pj_jq hp hq hj hjq, wbar]
    ring
  -- (ii) the pair `(j,p)`
  have hinner_j : ∀ j ∈ S.erase p,
      (∑ rr, ∑ ss, w j p rr ss * meAt S (twoStep j p rr ss T))
        = exc1Phase S p q * wbar w p j q j := by
    intro j hj
    have hjq : j ≠ q := fun h => hq (h ▸ mem_of_mem_erase hj)
    rw [hT]
    rw [sum_rs_pair_of_leftover (S := S) (T := insert q (S.erase p)) (a := j) (b := p)
      (q := q) (j := j) w hjq.symm (leftover_jp hj hq),
      meAt_twoStep_jp_qj hp hq hj hjq, meAt_twoStep_jp_jq hp hq hj hjq, wbar]
    rw [hw j p q j, hw j p j q]
    ring
  -- (iv) no contribution with `a ∈ S \ {p}` and `b ≠ p`
  have hzerob : ∀ a ∈ S.erase p, ∀ b, b ≠ p →
      (∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T)) = 0 := by
    intro a ha b hb
    refine Finset.sum_eq_zero fun rr _ => Finset.sum_eq_zero fun ss _ => ?_
    by_cases hz : meAt S (twoStep a b rr ss T) = 0
    · simp [hz]
    · exfalso
      obtain ⟨-, -, -, hab', hins⟩ := twoStep_support hz
      have hbS : b ∈ S := hins ▸ mem_insert_of_mem (mem_insert_self b _)
      have hbSp : b ∈ S.erase p := mem_erase.mpr ⟨hb, hbS⟩
      have haT : a ∈ T := by rw [hT]; exact mem_insert_of_mem ha
      have hbT : b ∈ T := by rw [hT]; exact mem_insert_of_mem hbSp
      have haX : a ∉ S \ {a, b} := fun h => (mem_sdiff.mp h).2 (mem_insert_self a {b})
      have hbX : b ∉ S \ {a, b} :=
        fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self b))
      have hqX : q ∉ S \ {a, b} := fun h => hq (mem_sdiff.mp h).1
      have hab : a ≠ b := fun h => hab' (by rw [h]; exact mem_insert_self b _)
      have haq : a ≠ q := fun h => hq (h ▸ mem_of_mem_erase ha)
      have hbq : b ≠ q := fun h => hq (h ▸ hbS)
      exact hz (meAt_twoStep_zero_of_three hab haq hbq haT haX hbT hbX hqT hqX)
  -- (v) no contribution with `a = p` and `b ∉ S \ {p}`
  have hzerop : ∀ b, b ∉ S.erase p →
      (∑ rr, ∑ ss, w p b rr ss * meAt S (twoStep p b rr ss T)) = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun rr _ => Finset.sum_eq_zero fun ss _ => ?_
    by_cases hz : meAt S (twoStep p b rr ss T) = 0
    · simp [hz]
    · exfalso
      obtain ⟨-, -, -, hab', hins⟩ := twoStep_support hz
      have hbS : b ∈ S := hins ▸ mem_insert_of_mem (mem_insert_self b _)
      have hbp : b = p := by
        by_contra h'
        exact hb (mem_erase.mpr ⟨h', hbS⟩)
      have hcontra : p ∈ insert b ((T.erase rr).erase ss) := by
        rw [← hbp]
        exact mem_insert_self b _
      exact hab' hcontra
  have hstep1 :
      (∑ a, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T))
        = ∑ a ∈ S, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T) := by
    refine (Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S) ?_).symm
    intro x _ hx
    exact hzeroa x hx
  have h1 : (∑ b, ∑ rr, ∑ ss, w p b rr ss * meAt S (twoStep p b rr ss T))
      = ∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j) := by
    have hsub : (∑ j ∈ S.erase p, ∑ rr, ∑ ss, w p j rr ss * meAt S (twoStep p j rr ss T))
        = ∑ b, ∑ rr, ∑ ss, w p b rr ss * meAt S (twoStep p b rr ss T) := by
      refine Finset.sum_subset (s₁ := S.erase p) (s₂ := Finset.univ) (Finset.subset_univ _) ?_
      intro x _ hx
      exact hzerop x hx
    rw [← hsub]
    exact Finset.sum_congr rfl fun j hj => hinner_p j hj
  have h2 : (∑ a ∈ S.erase p, ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T))
      = ∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun b => ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T)) p ?_ ?_]
    · exact hinner_j a ha
    · intro b _ hb
      exact hzerob a ha b hb
    · intro h; exact absurd (mem_univ p) h
  rw [hstep1, sum_erase_add' (fun a => ∑ b, ∑ rr, ∑ ss, w a b rr ss * meAt S (twoStep a b rr ss T)) hp,
    h1, h2, two_mul]

/-- **Slater–Condon rule for one substitution.** -/
theorem me_oneSubst (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ) {p q : ι} {S : Finset ι}
    (hp : p ∈ S) (hq : q ∉ S) (hh : ∀ a b, h a b = h b a)
    (hw : ∀ a b c d, w a b c d = w b a d c) :
    mePhased h w S (exc1 S p q) = h p q + ∑ j ∈ S.erase p, wbar w p j q j := by
  have hspec : exc1 S p q = some (insert q (S.erase p), exc1Phase S p q) := exc1_spec hp hq
  have hone := meOne_oneSubst (h := h) hp hq
  have htwo := meTwo_oneSubst (w := w) hp hq hw
  have hme : me h w S (insert q (S.erase p))
      = (∑ a, ∑ b, h a b * meAt S (oneStep a b (insert q (S.erase p))))
        + (1 / 2) * ∑ a, ∑ b, ∑ rr, ∑ ss,
            w a b rr ss * meAt S (twoStep a b rr ss (insert q (S.erase p))) := rfl
  rw [hspec]
  simp only [mePhased]
  rw [hme, hone, htwo]
  have hsq := exc1Phase_sq (S := S) (p := p) (q := q)
  have hsum : (∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j))
      = exc1Phase S p q * ∑ j ∈ S.erase p, wbar w p j q j := by
    rw [Finset.mul_sum]
  have key : exc1Phase S p q
      * (h p q * exc1Phase S p q
        + 1 / 2 * (2 * ∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j)))
      = h p q + ∑ j ∈ S.erase p, wbar w p j q j := by
    calc exc1Phase S p q
        * (h p q * exc1Phase S p q
          + 1 / 2 * (2 * ∑ j ∈ S.erase p, (exc1Phase S p q * wbar w p j q j)))
        = exc1Phase S p q
          * (h p q * exc1Phase S p q
            + 1 / 2 * (2 * (exc1Phase S p q * ∑ j ∈ S.erase p, wbar w p j q j))) := by
          rw [hsum]
      _ = (exc1Phase S p q * exc1Phase S p q) * h p q
          + (exc1Phase S p q * exc1Phase S p q) * ∑ j ∈ S.erase p, wbar w p j q j := by
          ring
      _ = h p q + ∑ j ∈ S.erase p, wbar w p j q j := by
          rw [hsq]; ring
  exact key





/-- **Slater–Condon rules** (bundled): the diagonal matrix element, the
one-substitution rule, the two-substitution rule and the vanishing of all
matrix elements for three or more substitutions. -/
theorem slater_condon (h : ι → ι → ℝ) (w : ι → ι → ι → ι → ℝ)
    (hh : ∀ a b, h a b = h b a) (hw : ∀ a b c d, w a b c d = w b a d c) :
    (∀ S : Finset ι,
        me h w S S = (∑ i ∈ S, h i i) + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), wbar w i j i j)
    ∧ (∀ (S : Finset ι) (p q : ι), p ∈ S → q ∉ S →
        mePhased h w S (exc1 S p q) = h p q + ∑ j ∈ S.erase p, wbar w p j q j)
    ∧ (∀ (S : Finset ι) (p q r s : ι), p ∈ S → q ∈ S → p ≠ q → r ∉ S → s ∉ S → r ≠ s →
        mePhased h w S (exc2 S p q r s) = wbar w p q r s)
    ∧ (∀ S T : Finset ι, 3 ≤ (S \ T).card → me h w S T = 0) := by
  refine ⟨fun S => me_diag h w S hh hw, fun S p q hp hq => me_oneSubst h w hp hq hh hw,
    fun S p q r s hp hq hpq hr hs hrs => me_twoSubst h w hp hq hpq hr hs hrs hh hw,
    fun S T h3 => me_zero_of_three h w S T h3⟩

section Nontriviality

/-- The diagonal rule on a one-orbital determinant reduces to the single
one-electron integral (the two-body sum is empty there). -/
theorem nontrivial_diag_singleton (h : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hh : ∀ a b, h a b = h b a) (hw : ∀ a b c d, w a b c d = w b a d c) :
    me h w ({0} : Finset (Fin 3)) {0} = h 0 0 := by
  have hA : (∑ i ∈ ({0} : Finset (Fin 3)), h i i) = h 0 0 := by simp
  have hB : (∑ i ∈ ({0} : Finset (Fin 3)),
      ∑ j ∈ ({0} : Finset (Fin 3)).filter (fun j => i < j), wbar w i j i j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_singleton] at hi
    subst hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_filter, Finset.mem_singleton] at hj
    exact absurd (hj.1 ▸ hj.2) (lt_irrefl (0 : Fin 3))
  rw [me_diag h w {0} hh hw, hA, hB]
  ring

/-- Three substitutions out of a five-orbital reference have zero coupling. -/
theorem nontrivial_zero_three (h : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    me h w ({0, 1, 2} : Finset (Fin 5)) {3, 4} = 0 := by
  refine me_zero_of_three h w _ _ ?_
  decide

/-- A concrete one-substitution phase equals `-1`. -/
theorem nontrivial_phase_one :
    exc1Phase ({0, 1} : Finset (Fin 3)) 0 2 = -1 := by
  have h1 : (({0, 1} : Finset (Fin 3)).filter (fun t => t < (0 : Fin 3))).card = 0 := by decide
  have h2 : (((({0, 1} : Finset (Fin 3)).erase 0)).filter (fun t => t < (2 : Fin 3))).card = 1 := by
    decide
  unfold exc1Phase occBelow
  rw [h1, h2]
  norm_num

/-- The antisymmetrized integral is antisymmetric under the pair swap. -/
theorem nontrivial_wbar_swap (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hw : ∀ a b c d, w a b c d = w b a d c) :
    wbar w 0 1 2 3 = wbar w 1 0 3 2 := by
  rw [wbar, wbar, hw 1 0 3 2, hw 1 0 2 3]

end Nontriviality

end SCOND
