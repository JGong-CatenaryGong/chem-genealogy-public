/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000025 "Einstein A/B Coefficient Detailed-Balance Relation"
  (Einstein 系数细平衡关系) v3
        ↔  TH-000038 "Stern–Volmer Quenching" (Stern–Volmer 猝灭理论) v3.

  Relation kind: `conditionalComposition`.

  Status: `proved`, conditional on the explicit bridge premise
  `ChemRelation.bridgePremise` (B1 same transition, B2 radiative intrinsic
  channel, B3 Einstein A/B conversion, B4 positivity/applicability, B5 purely
  radiative branch), which is a hypothesis of the main theorem and is registered
  in `bridge_premises` and `premise_gaps` of `report.json`.

  What is established / 建立的内容:
  * `ChemRelation.Result`: under `bridgePremise`, the right endpoint's intrinsic
    rate is decoded as `k0 = A21 + knr = C*B21 + knr`; the Stern–Volmer constant
    becomes `K_SV = kq/(C*B21 + knr)`; the right affine identity becomes
    `I0/I = 1 + K_SV*q`; the quencher rate is recovered as `kq = K_SV*k0`; the
    Einstein single-coefficient slope `kq/(C*B21)` is recovered exactly when
    `knr = 0`; and in that purely radiative branch the emission-route slope
    equals the degeneracy-weighted `B12`-route slope exactly when the left
    detailed balance `g1*B12 = g2*B21` holds.  The composition cites both
    accepted interfaces by name
    (`SternVolmer.sternVolmer_ratio_eq`,
    `Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff`, ...).
  * `ChemRelation.RegimeLimit`: at `knr = 0` the bridged result degenerates to
    the Einstein form depending only on `C*B21`.
  * `ChemRelation.NonradiativeBoundary`: at `knr > 0` the true slope is
    strictly smaller than the Einstein single-coefficient prediction, so the
    purely radiative bridge clause is load-bearing and the two theories are
    distinguishable in that branch.
  * `ChemRelation.Witness`, `ChemRelation.OffBridgeWitness` and
    `ChemRelation.NonradiativeWitness`: concrete non-empty instantiations,
    including the numbers of the two accepted examples (`g1=2, g2=1, B12=1,
    B21=2` for the left and `k0=2, kq=3, q=4` for the right).

  What is NOT claimed / 未声称:
  * no implication in either direction between the two cards;
  * no equivalence of the two theories;
  * no derivation of the Einstein A/B factor `C` or of the spontaneous rate
    `A21` from either accepted interface (they are bridge-side quantities);
  * no statement about static quenching, multiple fluorophore populations,
    triplet channels, photobleaching, reabsorption or high-intensity stimulated
    emission;
  * no numerical unit conversion.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Proofs
import Statements
