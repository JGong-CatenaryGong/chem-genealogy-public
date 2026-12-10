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
