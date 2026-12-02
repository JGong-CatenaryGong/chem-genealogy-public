/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Root module of the formalization artifact.

  Theory Card (statement_en): In the single-substrate Michaelis–Menten
  mechanism, imposing `d[ES]/dt ≈ 0` gives the quasi-steady-state rate
  `v = V_max S/(K_m + S)`, where `S` is substrate concentration and
  `V_max, K_m` are positive constants.  The card formalizes this algebraic
  consequence for the declared mechanism.  The approximation is not an
  exact identity for arbitrary initial conditions; it requires the
  intermediate to relax on a faster timescale than substrate depletion and
  does not cover cooperativity or time-dependent inhibition.

  Module layout:
  * `Definitions` — the Michaelis–Menten `Mechanism` with rate constants
    `k₁, k₋₁, k₂` and total enzyme `E_T`; `K_m`, `V_max`; the mass-action
    ES balance `esSteadyStateResidual`; the QSSA concentrations
    `qssaES`, `qssaFreeEnzyme` and rate `qssaRate`; the closed form
    `mmRate`; the state/trajectory predicates `IsQSSAState`,
    `IsQSSATrajectory`; and adapters `steadyStateApproxOf`,
    `qssaRateLaw` to the shared kernel interfaces.
  * `Proofs.Algebra` — the elementary real algebra: positivity of `K_m`
    and `V_max`, the factorisation
    `(k₁ S + k₋₁ + k₂)[ES] = k₁ E_T S`, the explicit solution for `[ES]`,
    range and monotonicity algebra, and the saturation identity.
  * `Proofs` — the algebraic core plus the kernel-interface projection
    lemmas for `SteadyStateApprox` and `RateLaw`.
  * `Statements` — uniqueness and existence of the QSSA state, the primary
    rate law `v = V_max S/(K_m + S)`, its closed-form and `mmRate`
    corollaries, trajectory-level versions, strict monotonicity and
    saturation, the failure of the steady-state condition at the initial
    state, and concrete non-triviality witnesses.

  Scope notes: the card's timescale-separation accuracy statement and the
  exclusion of cooperativity / time-dependent inhibition are scope
  boundaries, not re-derived dynamical error estimates.  They are recorded
  in `report.json` (`premise_gaps`, `limitations`).  No additional physical
  bridge premise is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload.  The artifact imports only
  `ChemLean.Kernel.Kinetics`; it deliberately avoids the umbrella Mathlib
  module so that validation stays within the compile-time budget.
-/
import Statements
