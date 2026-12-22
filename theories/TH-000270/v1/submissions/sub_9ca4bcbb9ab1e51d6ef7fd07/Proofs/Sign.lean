import Proofs.Matching

namespace WICK
namespace Matching
variable {n : ℕ}

/-- The position of `j` in the list of unpaired positions of a matching.
For an unpaired position this is the number of unpaired operators that occur
before it (the unpaired positions are listed in increasing order). -/
noncomputable def unpairedBefore (m : Matching n) (j : Fin n) : ℕ :=
  (unpairedPositions m).idxOf j

/-- The fermionic Wick sign, defined recursively by the standard contraction rule:
if the first position is unpaired it is removed without a sign; if it is paired
with the position `j` after the remaining positions are unfolded, the sign gets a
factor `(-1)^{number of unpaired positions before j}`. -/
noncomputable def signAux : (n : ℕ) → Matching n → ℤ
  | 0, _ => 1
  | n + 1, m =>
      match matchingToSplit n m with
      | Sum.inl m' => signAux n m'
      | Sum.inr x =>
          (-1 : ℤ) ^ unpairedBefore x.1.1 x.1.2 * signAux n x.1.1

noncomputable def matchingSign (m : Matching n) : ℤ := signAux n m
noncomputable def matchingSignC (m : Matching n) : ℂ := (matchingSign m : ℂ)

lemma matchingSign_addUnpaired_zero (m : Matching n) :
    matchingSign (addUnpaired m 0) = matchingSign m := by
  cases n with
  | zero =>
    simp [matchingSign, signAux, matchingToSplit_zero, eraseUnpaired_addUnpaired]
  | succ n =>
    have h : matchingToSplit (n + 1) (addUnpaired m 0) = Sum.inl m := by
      rw [matchingToSplit_succ_none _ (by simp), eraseUnpaired_addUnpaired]
    simp [matchingSign, h, signAux]

lemma matchingSign_insertPairAtZero (m : Matching n) (j : Fin n)
    (hj : m.partner j = none) :
    matchingSign (insertPairAtZero m j hj) =
      (-1 : ℤ) ^ unpairedBefore m j * matchingSign m := by
  unfold matchingSign
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    -- here m : Matching (n+1), j : Fin (n+1)
    have hsplit : matchingToSplit (n + 1) (insertPairAtZero m j hj) =
        Sum.inr (⟨(m, j), hj⟩ : {x : Matching (n + 1) × Fin (n + 1) //
          x.1.partner x.2 = none}) := by
      have h0 : (insertPairAtZero m j hj).partner 0 = some j.succ := by simp
      rw [matchingToSplit_succ_some _ h0]
      congr 1
      apply Subtype.ext
      simp only [Prod.mk.injEq]
      constructor
      · rw [invSucc_succ, erasePair_insertPairAtZero]
        exact addUnpaired_eraseUnpaired m j hj
      · exact invSucc_succ j
    simp only [hsplit, signAux]

end Matching
end WICK
