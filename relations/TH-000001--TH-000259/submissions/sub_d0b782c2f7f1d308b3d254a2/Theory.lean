/-
  Entry module for the relation package TH-000001 (v3) × TH-000259 (v1).

  Primary declaration: `ChemRelation.Result`.

  Left endpoint: TH-000001 v3, Born–Oppenheimer Approximation (namespace `BO`,
  submission `sub_1266695b8eaa37e931d89363`).
  Right endpoint: TH-000259 v1, Electron Pair Density from the Second-Order
  Reduced Density Matrix (namespace `PDEN2`, submission
  `sub_1641329c50292aa964f2176c`).

  Relation kind: `conditionalComposition`.  In a joint clamped-nuclei model whose
  truncated electronic manifold has `N = n + 2` states and whose clamped-nuclei
  wavefunction family satisfies B1, the single-surface domain of `BO` transports
  to relaxed parameters (`BO.domain_mono`) while the pair density of the same
  family is normalized at every geometry (`PDEN2.pairDensity_integral_eq`).  Under
  B2 the ordered state pairs constrained by the single-surface hypothesis are
  counted by `PDEN2.orderedPairCount`, so their number equals the value of the
  pair-density double integral.

  The excluded implications show that neither side supplies the other side's
  hypothesis without B1/B2, and `crossing_insensitive` shows that the pair-density
  normalization holds even at a geometry where no single-surface domain exists.
  No energy/gap/nonadiabaticity value is compared with a pair density, and no
  unit conversion between the SI quantities of `BO` and the atomic-unit
  convention of `PDEN2` is performed.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.witness_Result
#print axioms ChemRelation.witness_concrete_values
#print axioms ChemRelation.crossing_insensitive
#print axioms ChemRelation.crossing_concrete_values
#print axioms ChemRelation.not_bridgeFree_leftToRight
#print axioms ChemRelation.not_bridgeFree_rightToLeft
#print axioms ChemRelation.constrainedPairs_card
#print axioms ChemRelation.constrainedStates_card
#print axioms ChemRelation.constrainedStates_mul_eq_orderedPairCount
#print axioms ChemRelation.pairDensity_normalized_at
#print axioms ChemRelation.result
