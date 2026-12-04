/-
  ChemRelation — entry module for the relation probe between

    Left  : TH-000015 v3 — Competitive Inhibition (竞争性抑制, namespace `COMP`)
    Right : TH-000018 v3 — Mixed Inhibition (混合抑制, namespace `MIX`)

  Verdict: `regimeLimit` (proved).  The competitive rate law

      v_C(S) = COMP.competitiveRate V K S α = V·S/(α·K + S)

  is the exact `β = 1` parameter degeneration of the mixed-inhibition rate law

      v_M(S; β) = MIX.rate V K S α β = V·S/(α·K + β·S),

  under the explicit matched-parameter bridge
  `ChemRelation.MatchedParameterBridge` (same positive `V`, `K`, `α`, same
  substrate `S` and one molar unit system) and the competitive-slice premise
  `ChemRelation.CompetitiveSlice β` (`β = 1`).

  What is proved / 已证明内容
  ---------------------------
  * **Exact slice identity.**  On `β = 1` the two accepted interfaces give the
    same rate for every `V`, `K`, `S`, `α`: `ChemRelation.slice_identity`,
    `ChemRelation.leftRate_eq_rightRate_one`.  The left rate also equals the
    right card's own named competitive form `MIX.competitiveRate`
    (`ChemRelation.leftRate_eq_rightCompetitive`).
  * **Shared parent law.**  `COMP.mixedRate` and `MIX.rate` are the same
    closed form `V·S/(α·K + β·S)` on the whole parameter space
    (`ChemRelation.mixed_parent_identity`).
  * **Apparent parameters.**  `COMP.apparentVmax = MIX.apparentVmax` and
    `COMP.apparentKm = MIX.apparentKm` as functions
    (`ChemRelation.apparentVmax_identity`, `ChemRelation.apparentKm_identity`);
    on the slice the apparent pairs agree
    (`ChemRelation.leftApparentVmax_eq_rightApparentVmax`,
    `ChemRelation.leftApparentKm_eq_rightApparentKm`).
  * **Operational anchor.**  At `S = α·K` both cards give the same half-maximal
    rate `V/2` (`ChemRelation.shared_half_saturation`,
    `ChemRelation.right_half_saturation`).
  * **Exact parameter-slice criterion.**  For `S > 0`, `β > 0`, the right rate
    at `S` equals the left rate at `S` iff `β = 1`
    (`ChemRelation.agreement_iff`).  Off the slice the sign of the difference
    is exactly the sign of `1 - β`
    (`ChemRelation.rate_sub_rate`): `0 < β < 1` gives
    `v_C < v_M` (`ChemRelation.off_slice_below`), `1 < β` gives
    `v_M < v_C` (`ChemRelation.off_slice_above`), and `β ≠ 1` gives strict
    separation (`ChemRelation.off_slice_separated`).
  * **Regime limit.**  `v_M(S; β) → v_C(S)` as `β → 1`
    (`ChemRelation.tendsto_slice`).
  * **Nonempty witnesses.**  The bridge record is inhabited
    (`ChemRelation.demoBridge_premise`); at
    `(V,K,S,α,β) = (6,2,3,2,1)` both sides give `18/7`
    (`ChemRelation.witness_agreement`, `ChemRelation.witness_common_value`);
    at `(6,2,3,2,3)` the right side gives `18/13`, strictly different from the
    left side's `18/7` (`ChemRelation.witness_values`,
    `ChemRelation.witness_separation`).
  * **Boundary/exclusion.**  The agreement locus is exactly the slice
    (`ChemRelation.compatibility_boundary`,
    `ChemRelation.slice_is_unique_agreement`), and every positive off-slice
    point is an exclusion point (`ChemRelation.exclusion_point`,
    `ChemRelation.boundary_dichotomy`).

  What is not claimed / 未声明内容
  -------------------------------
  * No derivation of either rate law from micro-kinetics.  The left card's
    rapid-equilibrium condition and the identification `α = 1 + I/K_i` are not
    formalized here; `α` is used only as an accepted positive dimensionless
    card parameter.  The right card likewise declares its rate law.
  * No claim that the two theories are interchangeable outside `β = 1`.  The
    relation is a one-parameter degeneration; off the slice the rate
    observable separates the two laws, and the report records this as an
    exclusion region rather than an equivalence.
  * No comparison of trajectories, time-dependent inhibition, free-enzyme
    concentrations or internal observables such as `[ES]`, `[E]`, `[EI]`.
    The comparison is exactly the steady-state rate interface `v(S)`, at
    `S > 0` for every strict statement.  At `S = 0` both rates vanish for
    every `β`, so that point carries no distinguishing information.
  * No claim that `β = 1` is the only chemically meaningful slice of the mixed
    law; the right card's uncompetitive (`α = 1`) and pure-noncompetitive
    (`α = β`) slices are outside this probe's candidate space.

  Module layout / 模块布局
  ------------------------
  * `Proofs/LeftInterface.lean` — source-annotated verbatim `COMP` interface
    copy (TH-000015 v3, accepted submission
    `sub_38bb15332fcb696e7ca42ac2`, repo commit
    `e37b54cde1510bd147924d3e707503a63ba41378`);
  * `Proofs/RightInterface.lean` — source-annotated verbatim `MIX` interface
    copy (TH-000018 v3, accepted submission
    `sub_2fb71d11b4b729bd24c6c4bc`, repo commit
    `19a44c32df4d33ad98d58bc7764c6d5adaea3e36`);
  * `Definitions.lean` — `MatchedParameterBridge`, `CompetitiveSlice`,
    `bridgePremise`, the mapped rates/apparent parameters and `demoBridge`;
  * `Proofs.lean` — the slice identity, parent identity, apparent-parameter
    and half-saturation agreement, difference formula, agreement criterion,
    order regimes, separation, limit and nonempty witnesses;
  * `Statements.lean` — `ChemRelation.ResultStatement`, the primary
    declaration `ChemRelation.Result`, and the compatibility boundary /
    exclusion lemmas;
  * `Theory.lean` — this root module.

  Kernel compatibility: both endpoints are on kernel-1.0.0
  (leanprover/lean4:v4.36.0, mathlib v4.36.0), so
  `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No `sorry`, `admit`, custom axiom, `native_decide` or `unsafe` is used.
-/
import Statements

noncomputable section

namespace ChemRelation

/-- Entry-point re-export of the primary declaration. -/
theorem TheoryResult : ResultStatement := Result

end ChemRelation
