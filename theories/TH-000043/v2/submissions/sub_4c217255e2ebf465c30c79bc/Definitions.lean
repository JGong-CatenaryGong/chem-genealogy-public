/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Definitions module.

  Reported statement (Theory Card v2, statement_en):
  $E = E^O - \frac{RT}{nF}\ln Q$, where $Q$ is the reaction quotient and
  $n$ is the number of transferred electrons.

  Chinese statement (statement_zh): 电极电位相对标准电位的偏离由反应商决定，
  反应商越大，电位按对数关系降低。

  Scope notes: the Theory Card declares no formal premises
  (scope.premises = [], scope.assumptions = []). The reported equation is
  therefore formalized as the constitutive model itself. All quantities are
  modelled as real numbers; the domain conditions under which the physical
  reading is valid ($Q > 0$, $nF \ne 0$, and $R,T,n,F > 0$ for the sign
  statements) are NOT baked into these definitions and are kept as explicit
  hypotheses of the auxiliary results. See report.json (premise_gaps).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib

namespace Nernst

/-- The Nernst electrode potential
$$E = E^O - \frac{RT}{nF}\ln Q,$$
with standard potential `E0`, gas constant `R`, temperature `T`, number of
transferred electrons `n`, Faraday constant `F`, and reaction quotient `Q`.
All arguments are real numbers. The mathematical reading of the formula
requires $Q > 0$ and $nF \ne 0$; these are supplied as explicit hypotheses
in the results that need them rather than imposed on the definition. -/
noncomputable def electrodePotential (E0 R T n F Q : ℝ) : ℝ :=
  E0 - (R * T) / (n * F) * Real.log Q

/-- The predicate that a real number `E` is the electrode potential predicted
by the Nernst equation for the given parameters:
$$E = E^O - \frac{RT}{nF}\ln Q.$$ -/
def SatisfiesNernst (E E0 R T n F Q : ℝ) : Prop :=
  E = E0 - (R * T) / (n * F) * Real.log Q

end Nernst
