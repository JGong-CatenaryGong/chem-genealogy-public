/-
  ChemRelation — root module for the relation between

  * TH-000002 "Conical Intersection" (锥形交叉, namespace `CI`, version 3),
  * TH-000032 "Kasha Rule" (Kasha 规则, namespace `Kasha`, version 3).

  ## Verdict / 结论

  The two card-level results are zero-characterizations of nonnegative
  aggregates, but they concern different quantities in different models: an
  energy gap $\sqrt{(a-d)^2+4b^2}$ (energy units) versus a dimensionless
  upper-level emission yield.  No Theory Card supplies a literal map between
  `(a,b,d)` and `(rad,ic)`.  Under the **explicit formal encoding bridge**

      level 0: rad = 1, ic = 1 (lowest emitting level)
      level 1: rad = CI.gap a b d, ic = 1

  the Kasha zero-yield criterion is equivalent to the CI degeneracy criterion:

  * `ChemRelation.Result` — under `GapRateBridge`, `upperYield 0 = 0` iff
    `CI.gap a b d = 0` iff `a = d ∧ b = 0`; the bridge yield is
    $\mathrm{gap}/(\mathrm{gap}+1)$;
  * `ChemRelation.SharedZeroPattern` and
    `ChemRelation.ci_gap_zero_iff_components` — both criteria are instances of
    the same "sum of nonnegative components vanishes iff every component
    vanishes" principle (the mathematical coincidence that is certified here);
  * `ChemRelation.no_universal_implication` — without the bridge no implication
    holds in either direction, so the relation is bridge-conditional and not an
    unconditional equivalence between the two theories.

  The encoding is a formal comparison device only.  It does **not** assert that
  an energy gap is a rate constant, that a conical intersection causes Kasha
  behavior, or anything about real molecules.  Such physical bridges would need
  separate sources and are outside what this artifact proves.

  ## Endpoints / 端点

  * left: TH-000002, version 3, accepted artifact submission
    `sub_c0fddfebb75a0cfd6ee10afa`, repo commit
    `24bdc23c5843e25471f55c22db382205fe2d9aa5`, namespace `CI`; declarations
    used include `CI.gap_eq_zero_iff`, `CI.gap_eq_sqrt`, `CI.gap_nonneg`,
    `CI.conical_intersection_criterion`.
  * right: TH-000032, version 3, accepted artifact submission
    `sub_2ea1981f55bf59d5148861d8`, repo commit
    `bfbfa18da006b1ccce11bc8633d7bddb7631c465`, namespace `Kasha`; declarations
    used include `Kasha.LevelSystem`, `Kasha.LevelSystem.upperYield_eq_zero_iff`,
    `Kasha.LevelSystem.emissionContribution`, `Kasha.upperLevels`, and the
    concrete examples `Kasha.Examples.kashaSystem` /
    `Kasha.Examples.antiKashaSystem`.

  Kernel compatibility: both accepted endpoints use kernel-1.0.0 and
  leanprover/lean4:v4.36.0 (mathlib v4.36.0); the left artifact imports
  `ChemLean.Kernel.Spectral`.  The right artifact uses no kernel module.  No
  cross-version module is mixed: both sides enter as source-annotated interface
  copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
