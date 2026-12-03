/-
  ChemRelation — `conditionalComposition` exploration between TH-000114
  (Gibbs Phase Rule) and TH-000119 (Clausius–Clapeyron Phase-Coexistence
  Equation).

  Relation kind: `conditionalComposition`. Direction investigated:

      Gibbs phase rule at C = 1, P = 2   (F = 1)
            ──(B1: locus dimension = F)──▶
      one-parameter coexistence curve p(T)
            ──(Clausius–Clapeyron)──▶
      dp/dT = ΔS/ΔV and its ideal-vapor refinements.

  Verdict: `proved` for the conditional composition. On the explicit
  candidate space (single-component, two-phase, nonreacting, no extra
  constraints; regular coexistence curve; ideal-vapor model for the
  refinements):

  * the left interface unconditionally gives `F = 1` and `F' = -1` at
    `C = 1, P = 2`, and `F = 0` at `(1, 3)`, `F = 2` at `(2, 2)`; the
    right interface's one-curve model is therefore compatible exactly with
    the `F = 1` regime;
  * bridge B1 — the only interpretive premise — identifies the geometric
    dimension of the coexistence locus with the left phase-rule count; from
    it and the left counting identities the artifact derives
    `stateSpaceDimension = 2`, `locusDimension = 1` and codimension `1`;
  * the right interface's `Clapeyron.clapeyron_slope`,
    `Clapeyron.vapor_pressure_log_derivative` and
    `Clapeyron.constant_enthalpy_vapor_pressure` then apply to the bridge's
    coexistence curve, giving the slope, logarithmic and integrated
    vapor-pressure laws.

  Without B1 the left side has only an integer count and no curve; without
  the bridge's right-interface data the right side has only a conditional
  differential identity and no count. Neither side implies the other, which
  is why the relation is a conditional composition rather than an
  equivalence.

  Module layout:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000114 artifact (submission
    sub_39fc7a663cb0dbe243d59c6b, repo commit
    51bccab9b48b907ea7ad080cd2e5664be3f90021), namespace
    `GibbsPhaseRule`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000119 artifact (submission
    sub_c07fd67e57c638d14085f408, repo commit
    b405800f3c76104ae57d20237d9db5c98b9ae94b), namespace `Clapeyron`;
  * `Definitions.lean` — the explicit bridge structures B1–B5;
  * `Proofs.lean` — the left phase-rule restrictions, the derived bridge
    geometry, and the bridge-conditional right-interface theorems;
  * `Statements.lean` — `ChemRelation.Result` (`ResultStatement`) and the
    concrete nonempty witnesses, including the nonzero-slope bridge
    instance and the `F = 0` / `F = 2` boundary witnesses.

  Kernel compatibility: both endpoints use kernel-1.0.0
  (`ChemLean.Kernel.Stoichiometry` / `ChemLean.Kernel.Thermo`), so
  `kernel_compatibility = same`. Both accepted artifacts declare root module
  `Theory`; the copies are therefore the discipline v2 §3 interface copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
