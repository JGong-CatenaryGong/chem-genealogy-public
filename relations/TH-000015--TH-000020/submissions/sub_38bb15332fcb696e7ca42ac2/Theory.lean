/-
  ChemRelation — root module for the relation between

  * TH-000015 "Competitive Inhibition" (竞争性抑制, namespace `COMP`, version 3),
  * TH-000020 "Quasi-Steady-State Approximation" (准稳态近似, namespace `QSSA`,
    version 3).

  ## Verdict / 结论

  On a matched-parameter bridge (`V = M.Vmax`, `K = M.Km`, positive
  dimensionless competitive factor `α`) the two card-level rate laws are the
  same two-parameter Michaelis–Menten family under the apparent-parameter decode
  `K_m ↦ α·K`, and they are **distinguishable** at the steady-state rate
  interface whenever the inhibitor is present:

  * at `α = 1` (zero inhibitor) the two rate functions coincide identically
    (`ChemRelation.zero_inhibitor_agreement`);
  * at any **single** positive substrate concentration the two readings agree
    **iff** `α = 1` (`ChemRelation.agreement_iff`) — one positive reading
    decides the question, there is no crossing point for `α ≠ 1` other than the
    trivial `S = 0`;
  * for `1 < α` the competitive rate is strictly below the QSSA rate at every
    `S > 0` (`ChemRelation.strict_separation`), the gap being the apparent
    Michaelis-constant shift `K ↦ α·K`;
  * the competitive rate is exactly the QSSA closed form with `K_m := α·K`
    (`ChemRelation.decode_apparent_km`), a parameter-space statement that is
    **not** used as a same-parameter equivalence certificate.

  The bundled statement is `ChemRelation.Result`.  Chemical reading: the QSSA
  card is the uninhibited Michaelis–Menten base law of the same single-site
  mechanism; the competitive inhibitor keeps `V_max` and raises the apparent
  Michaelis constant to `α·K`, so any nonzero inhibitor level is visible in the
  rate observable.  The identification of the competitive `α = 1 + I/K_i`
  (inhibitor binding to the free enzyme `E`) with any QSSA quantity is **not**
  claimed: the QSSA card has no inhibitor at all and `α` enters the bridge as an
  independent positive parameter.

  ## Module layout / 模块布局

  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000015 v3 artifact (submission
    sub_b75f4dcc50904d69bd439045, repo commit
    5785ea6d268303d33cb9511b1a248273d53d1cd4; its `COMP` declarations
    originate in the earlier accepted artifact sub_c605f2a376e390287a20cb26),
    namespace `COMP`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000020 v3 artifact (submission
    sub_b748df5924b3854585235bdb, repo commit
    139fcf040c5d657a1430c6d311be8e83343b1497), namespace `QSSA`;
  * `Definitions.lean` — the matched-parameter bridge `MatchedBridge` with the
    explicit parameter identifications B2/B3 and the two rate observables;
  * `Proofs.lean` — bridge algebra: `rightRate_eq_shared`,
    `leftRate_of_alpha_eq_one`, `leftRate_eq_mm_apparent`,
    `leftRate_eq_decoded_qssa_form`;
  * `Statements.lean` — `ChemRelation.Result`, the zero-inhibitor agreement,
    the single-point criterion, strict separation, the parameter decode and the
    concrete non-empty witnesses in `ChemRelation.Examples`;
  * `Theory.lean` — this root module.

  ## Endpoints / 端点

  * left: TH-000015, version 3, accepted module `ChemRelation`, primary
    declaration `ChemRelation.Result`; this artifact uses only the embedded
    competitive-side declarations `COMP.*` and not that artifact's own relation
    conclusion.  Card primary declaration: `COMP.competitive_inhibition_law`.
  * right: TH-000020, version 3, accepted module `Theory`, card primary
    declaration `QSSA.Mechanism.qssa_rate_of_steadyState`.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Kinetics`), so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
