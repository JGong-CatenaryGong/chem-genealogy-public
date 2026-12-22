/-
  Entry module for the relation package TH-000220 × TH-000236.

  Primary declaration: `ChemRelation.Result`.

  The two accepted formalizations share only an energy scale: the left VPT2
  interface supplies vibrational level differences `G(v_final) - G(v_initial)`,
  and the right golden-rule interface accepts a single real energy gap `ΔE`.
  The candidate bridge B1 identifies those scalars explicitly.  The package
  proves that this bridge is satisfiable and that the two applicability
  conditions are independent, but it does not establish a substantive chemical
  implication, model equivalence, result equivalence, regime limit or
  observational equivalence.  The right interface has no map from VPT2 force
  constants, anharmonicity constants or resonance denominators to its
  populations, overlaps or broadened densities; the left interface has no rate,
  coupling or Franck-Condon weight.  No force constant, population, overlap,
  density or rate is identified across the two interfaces.
-/
import Statements
