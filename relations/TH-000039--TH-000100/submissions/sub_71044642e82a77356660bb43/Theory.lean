/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000039 "Stokes Shift" (Stokes 位移) v3
        ↔  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation"
           (Strickler–Berg积分吸收-发射关系) v3.

  Relation kind: `distinguishability` (with `conditionalComposition` as the
  supporting positive content).

  Status: `proved`, conditional on the explicit bridge premise
  `ChemRelation.bridgePremise`, which is a hypothesis of the main theorem and
  is registered in `bridge_premises` and `premise_gaps` of `report.json`.

  What is established / 建立的内容:
  * `ChemRelation.Result`: under `bridgePremise`, the left
    `StokesShift.stokesShift` equals the decoded line separation and $2\lambda$,
    while the right `SB.strickler_berg_theorem` on the bridged two-line band
    gives `bridgedBandRate` equal to the sum of the `SB.lineRate`s, equal to
    $\kappa n^2(g_l/g_u)g(2e_{00}^3+6e_{00}\lambda^2)$ and strictly positive.
  * `ChemRelation.Distinguishable`: two concrete models with the same left
    Stokes shift but different right bridged rates; no observational, result
    or model equivalence holds in the candidate space.
  * `ChemRelation.BridgeBoundary`: the bridge is inapplicable when
    $e_{00}\le\lambda$; `ChemRelation.ShapePremiseLoadBearing` shows the
    constant-moment premise cannot be dropped.
  * `ChemRelation.Witness`: a non-empty concrete instantiation.

  No claim of implication, equivalence, unit conversion between physical
  units, solvent contribution, spectral band shape or absolute emission
  energy prediction is made.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Statements
import Proofs
