/-
  ChemRelation — root module of the relation artifact.
  Relation between TH-000019 Noncompetitive Inhibition (非竞争性抑制) and
  TH-000020 Quasi-Steady-State Approximation (准稳态近似).

  Relation kind: `observationalEquivalence`.

  Result status: `proved`.

  What relation is established / 建立的关系:
  at the steady-state rate observable `v(S)` — the reaction rate as a
  function of substrate concentration `S` — the pure noncompetitive rate
  law of TH-000019 and the quasi-steady-state Michaelis–Menten rate law
  of TH-000020 generate exactly the same family of functions.

  * `ChemRelation.Result`: for every positive `V, K, α` there is a QSSA
    mechanism `M` with `M.Vmax = V/α` and `M.Km = K` such that
    `M.qssaRate S = NCOMP.noncompetitiveRate V K S α` for every `S`.
    The explicit bridge is `ChemRelation.ApparentParameterBridge`, which
    is exactly the left card's apparent-parameter statement
    (`apparent V_max = V/α`, `apparent K_m = K`). `bridge_satisfiable`
    proves the bridge is always realizable, so it is not an extra
    physical restriction.
  * `ChemRelation.Result_converse`: every QSSA mechanism and every
    positive `α` are reproduced by a pure noncompetitive law with
    `V = α·V_max` and `K = K_m`.
  * `ChemRelation.observationalFamily_eq`: the two rate-law families
    `ncompRateLawFamily` and `qssaRateLawFamily` are equal as sets of
    functions. This is the observational-equivalence statement.
  * Operational semantics are matched on both sides:
    `half_saturation_correspondence` (half-saturation at `K = K_m`) and
    `asymptote_correspondence` (common substrate asymptote `V/α = V_max`).

  What is NOT claimed / 未声称:
  * no physical derivation of one theory from the other;
  * no claim that an inhibitor is present in the QSSA mechanism, or that
    the two microscopic mechanisms are the same;
  * no identification of the microscopic kinetic parameters
    `(k₁, k₋₁, k₂, E_T)` with the phenomenological parameters `(V, K, α)`
    beyond the apparent pair `(V/α, K) = (V_max, K_m)`;
  * no trajectory-level identity: the exact QSSA condition fails at
    `[ES] = 0` (`qssa_condition_substantive`), and the right model has an
    internal `[ES]` observable absent from the left scalar law
    (`qssa_has_internal_complex`), so transient/internal measurements can
    distinguish the models beyond the steady-state rate interface;
  * partial inhibition / mixed mechanisms (`α ≠ β`) are outside the left
    card's scope; `diagonal_premise_substantive` records that the
    diagonal restriction is a genuine premise;
  * the QSSA timescale-separation accuracy condition is not formalized as
    a dynamical error estimate.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of the
    accepted TH-000019 artifact (sub_9c6b0f99802e378381b1fff7, repo commit
    505e1d21c488bad35d42e4efea3fe863fdec70c2), including the accepted
    primary declaration
    `NCOMP.noncompetitive_rate_of_mixed_diagonal`;
  * `Proofs.RightInterface` — source-annotated interface copy of the
    accepted TH-000020 artifact (sub_fba6407118bcdd0bc14a22ef, repo commit
    139fcf040c5d657a1430c6d311be8e83343b1497), including the accepted
    primary declaration `QSSA.Mechanism.qssa_rate_of_steadyState`;
  * `Definitions` — `ApparentParameterBridge`, the canonical
    `realizedMechanism`, and the rate-law families `ncompRateLawFamily`,
    `qssaRateLawFamily`;
  * `Proofs` — the pointwise correspondence, bridge satisfiability,
    shared half-saturation/asymptote semantics, gauge/non-identifiability
    lemmas, kernel `RateLaw` correspondence, and boundary witnesses (no
    `sorry`, no custom axiom);
  * `Statements` — primary declaration `ChemRelation.Result`, converse
    `ChemRelation.Result_converse`, observational equivalence
    `ChemRelation.observationalFamily_eq`, and the concrete nonempty
    witness `Examples.demoMechanism` / `Examples.demo_Result`.

  Why interface copies rather than imports: both accepted artifacts
  declare module `Theory`, so they cannot be imported simultaneously
  without a module-name clash. Relation discipline v2 section 3 permits
  source-annotated interface copies in this situation. The copied
  declaration names are exactly the accepted interface names and all
  proof texts are copied verbatim.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace ChemRelation

end ChemRelation

/-! Axiom audit of the primary relation declaration and its supporting
theorems; the expected output contains only `propext`,
`Classical.choice` and `Quot.sound` (or no axioms). -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.Result_converse
#print axioms ChemRelation.observationalFamily_eq
#print axioms ChemRelation.rate_correspondence
#print axioms ChemRelation.bridge_satisfiable
#print axioms ChemRelation.half_saturation_correspondence
#print axioms ChemRelation.asymptote_correspondence
#print axioms ChemRelation.Examples.demo_Result
#print axioms ChemRelation.Examples.demo_values
