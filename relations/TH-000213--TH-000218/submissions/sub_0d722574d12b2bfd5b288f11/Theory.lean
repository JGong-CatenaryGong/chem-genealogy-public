/-
  ChemLean relation package — entry file.

  Task job_5a6a313ef7c6993a76dd7c91 (explore_relation).
  Left:  TH-000213 Kato Electron–Nuclear and Electron–Electron Cusp Conditions (v1).
  Right: TH-000218 Exact Kohn–Sham Ionization-Potential Theorem and Piecewise Linearity (v1).

  Result status: not_established within the declared candidate space. The two
  accepted interfaces describe disjoint formal objects (a local radial
  coalescence profile vs. a fractional-electron ground-state energy curve);
  no shared declaration, observable, or sourced formal bridge connects them.
  The package records concrete exclusion lemmas for the strongest direct
  interface readings and a nonempty pair of coexisting witnesses.
-/
import Definitions
import Proofs
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.exclusion_profile_as_energy_fails
#print axioms ChemRelation.exclusion_direct_map_not_affine
#print axioms ChemRelation.exclusion_linearEnergy_not_cusp_balance
#print axioms ChemRelation.witness_coexisting_instances
#print axioms ChemRelation.witness_pair
