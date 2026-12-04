/-
  ChemRelation — root module for the relation between
  TH-000015 Competitive Inhibition (竞争性抑制, namespace `COMP`) and
  TH-000022 Uncompetitive Inhibition (反竞争性抑制, namespace `UNCOMP`).

  Verdict: the two card-level rate laws are different one-parameter slices of
  the same mixed-inhibition parent `V·S/(α·K + β·S)` (competitive = `β = 1`,
  uncompetitive = `α = 1`).  On a matched-parameter bridge they are
  observationally distinguishable at the steady-state rate interface: the rate
  functions agree on `S ≥ 0` iff both inhibition factors equal `1`; a single
  reading at `S > 0` agrees iff `(αL − 1)·K = (αR − 1)·S`; two measurements at
  `S = K` and `S = 2K` separate every other parameter pair.  At a matched
  factor `α > 1` the competitive curve is below the uncompetitive one for
  `S < K`, both take the value `V/(1 + α)` at `S = K`, and the competitive
  curve is above for `S > K`, the two never differing by more than the factor
  `α`.  The apparent pairs are `(V, αL·K)` and `(V/αR, K/αR)`: the left keeps
  `V_max`, the right keeps the ratio `V_max/K_m`.  The two rate-law families
  coincide with the Michaelis–Menten family under a parameter rewrite, which
  is a family-level coincidence and not a same-parameter equivalence: the
  matched-parameter bridge is what makes the two theories distinguishable.

  Module layout / 模块布局:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000015 artifact (submission sub_74fb3eec8c76113c6a61a75b, repo
    commit 5785ea6d268303d33cb9511b1a248273d53d1cd4; its `COMP` declarations
    originate in the accepted artifact sub_c605f2a376e390287a20cb26), namespace
    `COMP`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000022 v3 artifact (submission
    sub_5c990ad6b6982b11acbf88e9, repo commit
    0f85a337a7dc1efae03866b6f4c92e4216b39430), namespace `UNCOMP`;
  * `Definitions.lean` — the matched-parameter bridge `MatchedParameterBridge`
    and the two rate observables with their apparent parameters;
  * `Proofs.lean` — comparison criteria, agreement and crossing results,
    family reparametrization, apparent-parameter geometry, reciprocal
    symmetry and the mechanism-level transfer;
  * `Statements.lean` — `ChemRelation.Result` (`ResultStatement`), the
    compatibility boundary / exclusion-point corollaries and the concrete
    nonempty witnesses in `ChemRelation.Examples`;
  * `Theory.lean` — this root module.

  Endpoints / 端点:
  * left: TH-000015, version 3, accepted module `ChemRelation`, primary
    declaration `ChemRelation.Result`.  The accepted left module is itself a
    relation artifact (competitive vs noncompetitive inhibition); this
    artifact uses only its embedded competitive-side interface declarations.
  * right: TH-000022, version 3, accepted module `Theory`, primary declaration
    `UNCOMP.uncompetitive_inhibition_law`.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Kinetics`), so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
