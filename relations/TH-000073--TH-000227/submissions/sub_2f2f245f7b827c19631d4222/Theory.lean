import Definitions
import Statements
import Proofs

/-!
# Conditional composition of Kohn–Sham DFT and the adiabatic-connection integral

Entry module for the relation package.  `ChemRelation.KSACBridge` is the
explicit bridge between `TH-000073` and `TH-000227`; `ChemRelation.Result` is
the conditional composition theorem; `ChemRelation.witness` exhibits a
non-empty concrete bridge; and `ChemRelation.no_bridge_with_zero_xc` records
that the bridge's exchange–correlation identification is an independent
explicit premise.
-/

namespace ChemRelation

#print axioms Result
#print axioms witness
#print axioms no_bridge_with_zero_xc
#print axioms Result_witness_energy

end ChemRelation
