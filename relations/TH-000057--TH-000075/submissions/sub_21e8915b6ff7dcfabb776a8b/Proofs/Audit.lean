/-
  ChemRelation — Proofs/Audit.lean
  公理审计 / axiom audit

  【中文】本文件只做审计：打印主声明与各主要引理所依赖的公理，确认没有 `sorry`、
  没有自定义 `axiom`、没有 `native_decide`/`unsafe`；期望只剩 Lean 的三条标准公理
  （`propext`、`Classical.choice`、`Quot.sound`）。

  【English】Audit only: prints the axioms used by the primary declaration and the main
  lemmas, confirming there is no `sorry`, no custom `axiom`, and no
  `native_decide`/`unsafe`; only Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`) are expected.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.leftSlice_valueAt
#print axioms ChemRelation.rightSlice_valueAt
#print axioms ChemRelation.leftSlice_never_classifiable
#print axioms ChemRelation.no_transport_of_positiveDefinite
#print axioms ChemRelation.no_transport_of_transitionState
#print axioms ChemRelation.leftWitness
#print axioms ChemRelation.rightWitness
#print axioms ChemRelation.leftWitness_not_rightWitness
