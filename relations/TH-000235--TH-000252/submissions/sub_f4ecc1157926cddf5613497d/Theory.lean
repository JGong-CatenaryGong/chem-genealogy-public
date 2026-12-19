/-
  Entry module for the conditional composition between TH-000235 (Conical-
  Intersection Seam Accessibility in a Compact Confined Domain, v1) and
  TH-000252 (Aggregation Structure to Accessible-Configuration Confinement, v1).

  The main declaration `ChemRelation.Result` works in the shared bridge model
  class where the right-hand selected funnel `C` is the left-hand CI seam and
  the left-hand compact confined domain `D` is the right-hand solution
  accessible sublevel domain.  It combines:

  * right-hand accessible-domain inclusion `D_agg(E) ⊆ D_sol(E)`;
  * left-hand seam-accessibility dichotomy and positive-gap theorem;
  * right-hand barrier monotonicity under the two finite-barrier hypotheses;
  * transport of the accessible zero-gap point and of path exclusion from the
    solution domain to the aggregate domain;
  * the right-hand `+∞` barrier convention and its incompatibility with seam
    avoidance.

  The nonempty concrete witnesses `ChemRelation.witnessPositive` and
  `ChemRelation.witnessAccessible` realize the two complementary regimes on
  `Q = ℝ`.  This is a `conditionalComposition`; it is not a model or result
  equivalence of the two full theories, and no physical identification of
  aggregation-induced confinement with CI-seam accessibility is asserted.
-/
import Definitions
import Proofs
import Statements
