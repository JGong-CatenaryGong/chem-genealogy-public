/-
  Stokes Shift (TH-000039) — foundational-dependency audit.

  Compiling this module prints the dependency footprint of every main theorem
  and nontriviality witness.  Only `propext`, `Classical.choice` and
  `Quot.sound` may appear.
-/
import Theory

#print axioms StokesShift.genericShift_offset_invariant
#print axioms StokesShift.excitedSurface_offset
#print axioms StokesShift.stokes_shift_independent_of_e00
#print axioms StokesShift.stokes_shift_eq_two_lambda
#print axioms StokesShift.stokes_shift_eq_twice_reorganization_energy
#print axioms StokesShift.stokes_shift_pos
#print axioms StokesShift.stokes_shift_theorem
#print axioms StokesShift.offsetInvarianceStatement
#print axioms StokesShift.shiftEqualsTwoLambdaStatement
#print axioms StokesShift.shiftIndependentOfZeroZeroStatement
#print axioms StokesShift.twiceReorganizationStatement
#print axioms StokesShift.shiftPositivityStatement
#print axioms StokesShift.witness_numeric
#print axioms StokesShift.witness_shift_pos
#print axioms StokesShift.emission_varies_but_shift_constant
