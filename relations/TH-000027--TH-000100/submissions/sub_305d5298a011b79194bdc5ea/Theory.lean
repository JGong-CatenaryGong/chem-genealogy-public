/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000027 "Fluorescence-Phosphorescence" (荧光与磷光) v3
        ↔  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation"
           (Strickler–Berg积分吸收-发射关系) v3.

  Relation kind: `conditionalComposition`.

  Status: `proved`, conditional on the explicit bridge premise
  `ChemRelation.bridgePremise` (B1 rate identification, B2 nonradiative
  identification, B3 right applicability), which is a hypothesis of the main
  theorem and is registered in `bridge_premises` and `premise_gaps` of
  `report.json`.

  What is established / 建立的内容:
  * `ChemRelation.Result`: under `bridgePremise`, the left fluorescence and
    phosphorescence yields and their ratio acquire spectroscopic expressions in
    which the left `kF` is replaced by the right Strickler–Berg band rate; the
    right band identity `SB.bandRate_eq_sum_lineRates` turns that rate into the
    sum of the component `SB.lineRate`s; the right lifetime clause transports to
    the observed S₁ lifetime.
  * `ChemRelation.RegimeLimit`: at `kISC = 0` the two-state scheme degenerates
    to the right two-channel picture (`Φ_P = 0`, ratio `0`, `Φ_F` = right
    `SB.fluorescenceYield`).
  * `ChemRelation.BridgeBoundary` and `ChemRelation.BridgeLoadBearing`: the
    bridge is load-bearing; a concrete off-bridge model satisfies every clause
    except B1 and falsifies the composed yield formula.
  * `ChemRelation.Witness`: a non-empty concrete instantiation.

  No claim of implication in the reverse direction, of equivalence of the two
  theories, of any prediction of `kISC`, `kIC`, `kP`, `kNR`, or of any triplet
  spectroscopy is made.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Statements
import Proofs
