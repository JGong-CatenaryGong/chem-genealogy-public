import Statements

/-
  Conditional composition of TH-000252 and TH-000234.

  `ChemRelation.Result` uses the left accessible-domain and barrier theorems,
  constructs the right hard-confinement model by `toRightModel`, and applies
  `RIMCONF.rimconf_main`. The bridge premise remains explicit.
  `ChemRelation.witnessResult` and `ChemRelation.witness_nonempty` give a
  concrete nonempty instance. `ChemRelation.exclusion_barrier_mismatch`
  records why the composition is not promoted to general result equivalence.
-/
