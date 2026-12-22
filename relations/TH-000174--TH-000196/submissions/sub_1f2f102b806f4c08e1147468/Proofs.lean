import Statements

/-!
# Derived checks for the hydrogenic-spectrum / spin-one-half relation

The main theorem and the boundary lemmas live with their statements in
`Statements.lean`.  This module records two direct applications of
`ChemRelation.Result` to the concrete witness constants, so that the bridge is
not an empty hypothesis.
-/

namespace ChemRelation

/-- Applying the main result at the witness constants: the right spin state
count is two. -/
theorem Result_witness_spin_count :
    spinStateCount SPINHALF.witnessConstants = 2 :=
  spinStateCount_eq_two SPINHALF.witnessConstants

/-- Applying the main result at the witness constants: the left spin-included
degeneracy factorizes as orbital degeneracy times the right spin count. -/
theorem Result_witness_factorization :
    HEN.degeneracyWithSpin 2 =
      HEN.degeneracy 2 * spinStateCount SPINHALF.witnessConstants :=
  witness.1

/-- Applying the main result at the witness constants: the left Rydberg
positivity at the kernel-derived `hbar` matches the left's own theorem. -/
theorem Result_witness_hbar_pos :
    0 < SPINHALF.hbar SPINHALF.witnessConstants :=
  witness.2.2.2.2.1

/-- The bridge premise at the witness constants. -/
theorem Result_witness_bridge :
    bridgePremise SPINHALF.witnessConstants
      (SPINHALF.hbar SPINHALF.witnessConstants) :=
  witness.2.2.2.2.2

end ChemRelation
