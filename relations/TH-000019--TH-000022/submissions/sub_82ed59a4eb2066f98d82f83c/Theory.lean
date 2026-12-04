/-
  ChemRelation — root module of the relation artifact.
  Relation between TH-000019 Noncompetitive Inhibition (非竞争性抑制) and
  TH-000022 Uncompetitive Inhibition (反竞争性抑制).

  Relation kind: `distinguishability`.

  Result status: `proved`.

  What relation is established / 建立的关系:
  on a matched-parameter bridge (shared uninhibited `V`, `K`, shared substrate
  variable `S`, independent inhibition factors `αN`, `αU`), the pure
  noncompetitive rate law of TH-000019 and the uncompetitive rate law of
  TH-000022 are strictly distinguishable at the steady-state rate observable
  `v(S)` unless both inhibition factors equal one.

  * `ChemRelation.Result`: the bundled `ResultStatement`.  The two rate
    functions agree on `S ≥ 0` iff `αN = 1 ∧ αU = 1`; a single reading at
    `S > 0` agrees iff `(αN − 1)·K = (αU − αN)·S`; two readings at `S = K`
    and `S = 2K` separate every parameter pair except the uninhibited one;
    at a matched factor `α > 1` the noncompetitive rate is the uniform `1/α`
    scaling of the uninhibited rate and the uncompetitive rate lies strictly
    between them at every `S > 0`, with both curves sharing the value `0` at
    `S = 0` and the asymptote `V/α` at `S → ∞`.
  * `ChemRelation.distinguishability_statement`: failure of the boundary
    condition produces an explicit separating substrate concentration.
  * `ChemRelation.matched_rate_equivalence` / `boundary`: at a matched factor
    the rate functions coincide iff the common factor is one.
  * `ChemRelation.exclusion_point`: at a matched factor `α > 1`, `S = K` and
    `S = 2K` are concrete separating points.
  * `ChemRelation.rateLawFamily_eq`: after free reparametrization the two
    rate-law families are the same set of functions (the two-parameter
    Michaelis–Menten family).  This is a family-level observational
    coincidence, not a same-parameter equivalence.
  * `ChemRelation.mechanism_transfer` / `ChemRelation.law_realization`: the
    right rapid-equilibrium mechanism and the left noncompetitive law
    reproduce each other at the observation interface.

  What is NOT claimed / 未声称:
  * no physical derivation of one theory from the other;
  * no claim that one and the same inhibitor mechanism realizes both cards:
    noncompetitive (diagonal) and uncompetitive inhibition are different
    slices of the mixed-inhibition parent and, as inhibitor mechanisms, are
    mutually exclusive;
  * no identification of the two inhibition factors `αN`, `αU`; they are
    independent positive parameters of the bridge, and `αN = αU` is only an
    explicit hypothesis of the matched-factor clauses;
  * no trajectory-level identity and no microscopic derivation of either
    rate law: the left card's law is inherited from the mixed-inhibition
    model, and the right card's rapid-equilibrium mechanism is only used at
    the algebraic rate level;
  * partial inhibition (`αN ≠ 1` beyond the diagonal) and mixed mechanisms
    outside the cards' scope are not covered;
  * no timescale-separation or singular-perturbation error estimate is
    transferred.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of the accepted
    TH-000019 artifact (sub_b1a2dde3f8ab58d4f6e018f6, repo commit
    bbbc58fa316d70a380be3c5e3e889df99e85409d), carrying the embedded
    `NCOMP` interface, including the card primary declaration
    `NCOMP.noncompetitive_rate_of_mixed_diagonal`;
  * `Proofs.RightInterface` — source-annotated interface copy of the accepted
    TH-000022 artifact (sub_5c990ad6b6982b11acbf88e9, repo commit
    0f85a337a7dc1efae03866b6f4c92e4216b39430), including the card primary
    declaration `UNCOMP.uncompetitive_inhibition_law`;
  * `Definitions` — `MatchedParameterBridge`, its rate/apparent-parameter
    projections, the two rate-law families, the common Michaelis–Menten
    family, and the canonical realizing mechanism;
  * `Proofs` — the pointwise comparison criteria, the identity and two-point
    criteria, the unique crossing point, matched-factor separation/scaling/
    asymptote, family coincidence, apparent-parameter geometry, mechanism
    transfer and card-level anchors (no `sorry`, no custom axiom);
  * `Statements` — primary declaration `ChemRelation.Result`, named
    corollaries, and the concrete nonempty witnesses in `Examples`.

  Why interface copies rather than imports: both accepted artifacts declare
  the module `Theory`, so they cannot be imported simultaneously without a
  module-name clash.  Relation discipline v2 section 3 permits
  source-annotated interface copies in this situation.  The copied
  declaration names are exactly the accepted interface names.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace ChemRelation

end ChemRelation

/-! Axiom audit of the primary relation declaration and its supporting
theorems; the expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.distinguishability_statement
#print axioms ChemRelation.matched_rate_equivalence
#print axioms ChemRelation.boundary
#print axioms ChemRelation.exclusion_point
#print axioms ChemRelation.rateLawFamily_eq
#print axioms ChemRelation.mechanism_transfer
#print axioms ChemRelation.law_realization
#print axioms ChemRelation.Examples.demo_Result
#print axioms ChemRelation.Examples.demo_mechanism_transfer
