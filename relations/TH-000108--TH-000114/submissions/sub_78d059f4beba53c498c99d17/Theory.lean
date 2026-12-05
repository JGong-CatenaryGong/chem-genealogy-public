/-
  ChemRelation — root entry module for the relation probe between

  * TH-000108 v3 "Legendre Transformation of Thermodynamic Potentials"
    (热力学势的 Legendre 变换), and
  * TH-000114 v3 "Gibbs Phase Rule" (Gibbs 相律).

  Relation kind: `conditionalComposition`.

  The main declaration is `ChemRelation.Result`: under the explicit
  `ChemRelation.PhaseBridge` (each right-hand phase is a left-hand
  thermodynamic process, with a common temperature and pressure at the
  bridge parameter and matching component/phase counts), the right-hand
  phase rule and fixed-`T,p` count are combined with the left-hand Gibbs
  differential.  At fixed `T` and `p` the total Gibbs energy of the phase
  family is stationary under every component-conserving transfer if and
  only if every species has the same chemical potential in all phases;
  this identifies the right-hand $C(P-1)$ chemical constraints with the
  first-order equilibrium conditions of the left-hand Gibbs energy.

  The artifact does not claim model equivalence, result equivalence or a
  derivation of the phase rule from the Legendre formalism.  All bridge
  premises are explicit fields/hypotheses.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
