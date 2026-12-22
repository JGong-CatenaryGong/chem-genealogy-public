import Definitions
import Statements
import Proofs

/-!
# Hydrogenic Coulomb spectrum and the spin-one-half algebra: cross-theory relation

Entry module for the relation package.  `ChemRelation.Result` proves that the
right `TH-000196` spin-one-half formalization supplies the two left
`TH-000174` inputs that the left statement treats as parameters or as a
hard-coded factor:

* `SPINHALF.hbar C > 0` discharges the left `hbar`-positivity hypothesis and
  makes `HEN.rydberg_pos` applicable at `hbar = SPINHALF.hbar C`;
* `spinStateCount C = 2` (two one-dimensional `S_z` eigenspaces) matches the
  factor `2` in `HEN.degeneracyWithSpin n = 2 * HEN.degeneracy n`, so the
  left spin-included degeneracy equals `n^2 * spinStateCount C = 2 n^2`.

`ChemRelation.spin_multiplicity_two_necessary` shows the factor `2` is
essential: a different hypothetical spin multiplicity is distinguishable.
`ChemRelation.spin_doublet_not_orbital_shell` records that the spin doublet is
not an integer-`l` orbital shell.  The relation does not identify a
Hamiltonian, Hilbert space, energy eigenvalue or radial wavefunction.
-/

namespace ChemRelation

#print axioms Result
#print axioms spinStateCount_eq_two
#print axioms spin_multiplicity_two_necessary
#print axioms spin_doublet_not_orbital_shell
#print axioms witness

end ChemRelation
