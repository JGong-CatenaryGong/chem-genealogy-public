/-
  ChemRelation — root module for the `distinguishability` exploration between
  TH-000015 Competitive Inhibition (竞争性抑制, namespace `COMP`) and
  TH-000019 Noncompetitive Inhibition (非竞争性抑制, namespace `NCOMP`).

  Verdict: the two card-level rate laws are different one-parameter slices of
  the same mixed-inhibition parent `V·S/(α·K + β·S)` (competitive = `β = 1`,
  noncompetitive = `α = β`).  On a matched parameter bridge they are
  observationally distinguishable at the steady-state rate interface: the
  rate functions agree on `S ≥ 0` iff both inhibition factors equal `1`, and
  two measurements at `S = K` and `S = 2K` separate every other parameter
  pair.  At the uninhibited point `α = 1` both reduce to the common
  Michaelis–Menten law; at a matched factor the apparent parameters differ
  componentwise by `α`.  The two rate-law families are mutually contained
  under an `α = 1` reparametrization (`V ↦ V/α` or `K ↦ αK`), which is a
  parameter-space coincidence, not a same-parameter equivalence.

  Module layout / 模块布局:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000015 artifact (submission
    sub_c605f2a376e390287a20cb26, repo commit
    6790fd429f748674e7746df2a19fcccd780a3ae8), namespace `COMP`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    NCOMP side of the accepted TH-000019 v3 artifact (submission
    sub_b1a2dde3f8ab58d4f6e018f6, repo commit
    bbbc58fa316d70a380be3c5e3e889df99e85409d), namespace `NCOMP`;
  * `Definitions.lean` — the matched-parameter bridge `RateLawBridge` and the
    two rate observables;
  * `Proofs.lean` — slice identities, the exact agreement criterion, the
    two-point criterion, the uninhibited boundary, the apparent-parameter
    scaling, and the family reparametrization identities;
  * `Statements.lean` — `ChemRelation.Result` (`ResultStatement`) and the
    concrete nonempty witnesses in `ChemRelation.Examples`;
  * `Theory.lean` — this root module.

  Endpoints / 端点:
  * left: TH-000015, version 3, accepted module `Theory`, primary declaration
    `COMP.competitive_inhibition_law`;
  * right: TH-000019, version 3, accepted module `ChemRelation`, primary
    declaration `ChemRelation.Result`.  The accepted right module is itself a
    relation artifact (NCOMP vs QSSA); this artifact uses only its NCOMP-side
    interface declarations.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Kinetics`), so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
