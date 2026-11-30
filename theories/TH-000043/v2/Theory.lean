/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Root module of the formalization artifact.

  Theory Card (statement_en):
  $E = E^O - \frac{RT}{nF}\ln Q$, where $Q$ is the reaction quotient and
  $n$ is the number of transferred electrons.

  Modules:
  * `Definitions` — the Nernst model potential `electrodePotential` and the
    predicate `SatisfiesNernst`.
  * `Statements` — the reported equation, uniqueness of the modelled
    potential, and the required non-triviality checks.
  * `Proofs.Analysis` — auxiliary consistency checks derived from the
    reported model (deviation form, sign of the deviation, strict
    anti-monotonicity in the reaction quotient, inversion for $Q$, and the
    standard-state characterization).

  Scope notes: the Theory Card declares no formal premises, so the reported
  equation is formalized as the constitutive model itself; no thermodynamic
  derivation from $\Delta G = -nFE$ is claimed. Domain conditions needed for
  the physical reading ($Q > 0$, $nF \ne 0$, $R,T,n,F > 0$) are explicit
  hypotheses of the auxiliary results. See report.json (premise_gaps).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs
