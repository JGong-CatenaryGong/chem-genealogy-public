/-
  Theory TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  (反应焓与反应熵的 Kirchhoff 温度定律)
  Root module of the formalization artifact.

  Theory Card (statement_en):
  For a reaction at fixed pressure and fixed standard-state convention, define
  $\Delta_rC_p^\circ=\sum_i\nu_iC_{p,i}^\circ$.  Then
  $(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ$ and
  $(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T$ for $T>0$.
  Therefore
  $\Delta_rH^\circ(T_2)=\Delta_rH^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)\,dT$
  and
  $\Delta_rS^\circ(T_2)=\Delta_rS^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)/T\,dT$.
  If a reactant or product changes phase in the interval, its transition
  enthalpy or entropy must be included explicitly rather than using one
  globally smooth heat-capacity function.

  Modules:
  * `Definitions` — the finite stoichiometric reaction heat capacity
    `reactionHeatCapacity`, the smooth standard-state model
    `KirchhoffSystem` carrying the two derivative laws as explicit fields,
    and the phase-transition model `PhaseTransitionSystem` with explicit
    branch data and transition enthalpy/entropy.
  * `Statements` — the derivative forms, the two integrated laws, the
    phase-transition formulas, and the non-differentiability of the
    piecewise enthalpy at the transition (so no globally smooth heat
    capacity can cross the transition).
  * `Proofs.Examples` — a temperature-dependent two-species model and a
    phase-transition model, with concrete checks of every main law.

  Scope notes: the two derivative laws are the reported constitutive content
  of the theory and are kept as explicit structure fields; the integrated
  laws are proved from them by the fundamental theorem of calculus.  The
  phase-transition clause is formalized by splitting the temperature
  interval at the transition and adding the explicit transition terms.  All
  additional regularity/applicability assumptions are recorded in
  report.json (premise_gaps); no thermodynamic bridge premise is invented.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs
