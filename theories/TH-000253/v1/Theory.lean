import Definitions
import Statements
import Proofs

/-!
# Nonadiabatic Crossing and Funnel Dynamics (TH-000253)

This artifact formalizes the population-level bridge of the agent-specified
independent repeated-attempt Landau–Zener funnel model.  For `ν > 0`,
`V ≠ 0`, `ħ > 0`, and `|α| > 0` with `α = d(E₁ - E₂)/dt`, it defines

* the linear two-state Landau–Zener exponent `γ = 2π V²/(ħ|α|)`
  (`AIEDYN.gammaOf`),
* the reference-diabatic probability per attempt `P_dia = exp(-γ)`
  (`AIEDYN.pdia`) and the selected passage probability `p = 1 - exp(-γ)`
  (`AIEDYN.passageProb`),
* the discrete survival and cumulative passage probabilities
  `S_n = P_dia^n` and `1 - S_n` (`AIEDYN.survivalAfter`,
  `AIEDYN.cumulativePassage`),
* the geometric attempt-count mass and mean number of attempts
  (`AIEDYN.firstPassageMass`, `AIEDYN.meanAttempts`),
* the effective funnel hazard `k_f = ν p` (`AIEDYN.funnelHazard`),
  the continuous-time survival function `S(t) = exp(-k_f t)`
  (`AIEDYN.survivalTime`), and the mean first-passage time `τ_f = 1/k_f`
  (`AIEDYN.meanFirstPassageTime`).

The main summary `AIEDYN.funnel_model_summary` collects positivity of `γ` and
`p`, the survival formula `S_n = exp(-nγ)`, the cumulative passage
`1 - exp(-nγ)`, the mean attempts `1/p`, the hazard formula
`k_f = ν(1 - exp(-γ))`, positivity of the survival function, the mean time
`1/k_f`, and the strict hazard comparison `k_{f,agg} < k_{f,sol}` for common
`γ` and `0 < ν_agg < ν_sol`.  The Poisson-thinning identity is
`AIEDYN.poissonNoPassage_eq_survivalTime`, and
`AIEDYN.survivalTime_integral_eq_meanFirstPassageTime` identifies `τ_f` with
the time integral of `S(t)`.

The artifact does not claim coherent multiple crossings, memory, non-Poisson or
regularly spaced attempt times, outcome correlations, dephasing, or that
aggregation necessarily reduces `ν` or controls `γ`.  Assigning the selected
passage outcome to an actual aggregation-induced emission mechanism requires
independent electronic-structure and dynamical evidence.
-/
