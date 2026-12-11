/-
ChemLean theory TH-000189 — Schulz–Zimm chain-length distribution and dispersity
(Schulz–Zimm 链长分布与分散度).

Entry point of the formalization.  It re-exports the three layers:

* `Definitions.lean` — densities, moments, dispersities, dimensional scaffolding;
* `Statements.lean`  — the card's claims as closed `Prop` specifications;
* `Proofs.lean`      — the theorems, with `ChemLean.SZD.main` bundling all claims.

Main results (fully qualified names):

* `ChemLean.SZD.moment_formula`               — `E[X^r] = Γ(k+r)/(k^r Γ(k))`, `r > -k`
* `ChemLean.SZD.numberDensity_integral_eq_one` — `∫_0^∞ f_k = 1`
* `ChemLean.SZD.moment_one`                   — `E[X] = 1`
* `ChemLean.SZD.moment_two`                   — `E[X²] = (k+1)/k`
* `ChemLean.SZD.variance_eq`                  — `Var(X) = 1/k`
* `ChemLean.SZD.dispersity_eq`                — `D = M_w/M_n = 1 + 1/k`
* `ChemLean.SZD.dispersity_tendsto_one`       — `D → 1` as `k → ∞`
* `ChemLean.SZD.massDensity_integral_eq_one`  — `∫_0^∞ w_k = 1`
* `ChemLean.SZD.numberDensity_lt_massDensity` — the factor `x` between conventions
* `ChemLean.SZD.main`                         — all of the above bundled
-/
import Definitions
import Statements
import Proofs
