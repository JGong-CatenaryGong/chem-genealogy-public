/-
  ChemRelation — root module for the `resultEquivalence` exploration between
  TH-000020 (Quasi-Steady-State Approximation / QSSA) and TH-000022
  (Uncompetitive Inhibition / UNCOMP).

  Verdict: `proved`, relation kind `resultEquivalence`.

  On the explicit bridge slice the two accepted rate laws are the same
  function of the substrate concentration:

  * `α = 1`, `V = V_max`, `K = K_m` gives the uninhibited QSSA/Michaelis–Menten
    law exactly (`ChemRelation.Result`, field `uninhibited_equivalence`);
  * for general `α > 0` the uncompetitive law is the Michaelis–Menten law with
    apparent parameters `V/α`, `K/α`, and every such law is realised by a
    formal QSSA mechanism (`apparent_reparametrization`, `qssa_representation`);
  * for `α > 1` the rates are strictly separated at every `S > 0`
    (`strict_distinguishability`), which answers the distinguishability
    question for the case where the bridge premise fails.

  The bridge premises (shared substrate coordinate, uninhibited parameter
  matching, apparent-parameter reparametrization) are explicit hypotheses in
  `Definitions.lean` and are recorded in `manifest.json` / `report.json`.
  No claim is made that the two theories describe the same physical process,
  nor that the formal mechanism `mechanismOf` is physically realised.

  Module layout:
  * `Proofs/LeftInterface.lean` — source-annotated copy of TH-000020 v3
    (submission `sub_fba6407118bcdd0bc14a22ef`, commit
    `139fcf040c5d657a1430c6d311be8e83343b1497`), namespace `QSSA`;
  * `Proofs/RightInterface.lean` — source-annotated copy of TH-000022 v3
    (submission `sub_5c990ad6b6982b11acbf88e9`, commit
    `0f85a337a7dc1efae03866b6f4c92e4216b39430`), namespace `UNCOMP`;
  * `Definitions.lean` — bridges B1–B3 and the formal realisation
    `mechanismOf`;
  * `Proofs.lean` — the equivalence, representation, separation and
    mechanism-level zero-inhibitor lemmas;
  * `Statements.lean` — `ChemRelation.ResultStatement`,
    `ChemRelation.Result`, the boundary lemma and concrete witnesses.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Kinetics`, leanprover/lean4:v4.36.0, mathlib v4.36.0),
  so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
