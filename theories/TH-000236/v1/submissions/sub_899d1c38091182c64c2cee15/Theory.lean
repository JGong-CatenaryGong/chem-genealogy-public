import Definitions
import Statements
import Proofs

/-!
# Non-CI Vibronic Relaxation and Franck–Condon-Weighted Nonradiative Rates (TH-000236)

This artifact formalizes the weak-coupling golden-rule model
`k_nr = γ |V|² W` with Franck–Condon-weighted final-state density
`W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE) ≥ 0`, where populations satisfy
`p_μ ≥ 0`, overlaps are `θ_{μν}`, and broadened densities `F_{μν}` are
nonnegative. The model data contain no conical-intersection coordinate or
trajectory.

Main declarations:

* `NCVR.fcWeightedDensity_nonnegative`: `W ≥ 0`.
* `NCVR.nonradiativeRate_positive`: if `γ > 0`, `V ≠ 0`, `W > 0`, then
  `k_nr > 0`, with no conical intersection required.
* `NCVR.environmentRate_positive_noCI`: the same positivity result for a
  model-level golden-rule environment.
* `NCVR.nonradiativeRate_aggregation_lt` and
  `NCVR.environmentRate_aggregation_lt`: shared `γ > 0` and nonzero `V`, with
  `0 ≤ W_agg < W_sol`, imply `k_nr,agg < k_nr,sol`.
* `NCVR.quantumYield_increases` and
  `NCVR.environmentYield_aggregation_gt`: with shared `k_r > 0`, the decrease
  in `k_nr` increases `Φ = k_r/(k_r + k_nr)`.
* `NCVR.goldenRuleRateRelations`: bundled primary theorem combining
  positivity, the aggregation rate inequality, and the quantum-yield increase.

The model does not derive how aggregation changes `W`; strong-coupling
dynamics, CI-specific trajectories, and non-Condon radiative enhancement are
outside the formalized scope. Bilingual summary: the artifacts and rationale
are documented in `manifest.json` and `report.json` with paired `_zh`/`_en`
fields.
-/
