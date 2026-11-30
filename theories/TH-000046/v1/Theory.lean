/-
  Theory TH-000046 — Avrami Equation (Avrami 相变动力学方程)
  Root module of the formalization artifact.

  Theory Card (statement_en):
  $X(t) = 1 - \exp(-k t^n)$, where $X(t)$ is the transformed fraction,
  $k$ is a rate constant, and $n$ is the Avrami exponent.

  Modules:
  * `Definitions` — the Avrami model curve `transformedFraction` and the
    predicate `FollowsAvrami`.
  * `Statements` — the reported equation, uniqueness of the modeled curve,
    and the required non-triviality checks.
  * `Proofs.AvramiAnalysis` — auxiliary consistency checks derived from the
    reported model (range, strict increase, Avrami-plot linearization).

  Scope notes: the Theory Card declares no formal premises, so the reported
  equation is formalized as the constitutive model itself; no nucleation-
  and-growth mechanism derivation is claimed. See report.json (premise_gap).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs
