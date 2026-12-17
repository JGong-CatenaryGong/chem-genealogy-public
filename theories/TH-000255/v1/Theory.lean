import Definitions
import Statements
import Proofs

/-!
# Heterogeneous Confinement and Curvature of Ensemble Fluorescence Decay (TH-000255)

This artifact formalizes the finite heterogeneous local-decay model of the
Theory Card. A model `M : DecayModel ι` consists of a finite index type `ι` of
local environments, positive weights `w_i > 0` with `∑ i, w_i = 1`, and local
decay rates `λ_i ≥ 0` in inverse-time units. The normalized emission trace is

  `emission M t = ∑ i, w_i * Real.exp (-(λ_i * t))`.

Main declarations:

* `AIEHET.initial_emission_normalization`: `I(0) = 1`.
* `AIEHET.initial_log_slope`: `-I'(0) = λ̄ = ∑ i, w_i λ_i`.
* `AIEHET.initial_log_derivative`: `-I'(0)/I(0) = λ̄`.
* `AIEHET.initial_second_derivative`: `I''(0) = ∑ i, w_i λ_i²`.
* `AIEHET.curvature_variance_identity`:
  `I''(0) * I(0) - (I'(0))² = ∑ i, w_i (λ_i - λ̄)² = Var_w(λ)`.
* `AIEHET.curvature_nonnegative`:
  `I''(0) * I(0) - (I'(0))² ≥ 0`.
* `AIEHET.curvature_strict_iff`: the inequality is strict iff there exist two
  environments with distinct decay rates.
* `AIEHET.curvature_zero_iff`: the curvature invariant vanishes iff all rates
  coincide.
* `AIEHET.aiehet_main`: bundled primary theorem combining the above.

The criterion is a non-exponential curvature signature of rate heterogeneity
only. It does not prove that heterogeneity arises from amorphous packing,
defects, multiple chemical species, or any particular AIE mechanism; finite
time windows, noise, instrument-response convolution, and spectral overlap
require an extended measurement model. Bilingual metadata is provided in
`manifest.json` and `report.json` with paired `_zh`/`_en` fields.
-/
