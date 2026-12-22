import Statements

/-!
# Siegert circular-Gaussian field and intensity correlations (TH-000283)

Formalization of the Siegert relation for a stationary, zero-mean, circular complex Gaussian
optical field `E(t)` (SI `V·m⁻¹`) with intensity `I(t) = |E(t)|²` (SI `V²·m⁻²`) under ideal
homodyne detection.

Model class (`Siegert.CircularGaussianField`): the ensemble average `⟨·⟩` is a total complex-linear,
conjugation-compatible, order-preserving functional on observables, the field has zero mean, the
pseudo-covariance `⟨E(t)E(t')⟩` vanishes (circularity), the two-point field correlation is
translation invariant (stationarity), the circular-Gaussian fourth-moment factorization holds, and
`0 < ⟨I⟩`.

Exported results:

* `Siegert.g2_eq_one_add_norm_sq_g1` — **primary theorem**: `g²(τ) = 1 + |g¹(τ)|²` for every delay;
* `Siegert.intensityCorrelation_eq` — `⟨I(t)I(t')⟩ = ⟨I(t)⟩⟨I(t')⟩ + |⟨E*(t)E(t')⟩|²`;
* `Siegert.g1_time_independent`, `Siegert.g2_time_independent` — the correlations do not depend on
  the reference time;
* `Siegert.g1_zero_delay`, `Siegert.g2_zero_delay_eq_two`, `Siegert.norm_g1_le_one`,
  `Siegert.g2_bounds` — zero-delay coherence and the bounds `|g¹| ≤ 1`, `1 ≤ g² ≤ 2`;
* `Siegert.ideal_baseline_coherence_forced` — the experimental form `g² = B + β|g¹|²` forces
  `B = 1`, `β = 1` unless `|g¹|` is constant;
* `Siegert.siegert_of_moment_data` — the same conclusion with every hypothesis spelled out;
* `Siegert.phaseField_siegert_fails`, `Siegert.signField_siegert_fails`,
  `Siegert.driftField_siegert_fails` — necessity of Gaussianity, circularity and stationarity.

File layout: `Definitions.lean` (dimensions, ensemble data, model class, toy ensembles),
`Proofs.lean` (moment lemmas, fourth-moment factorization, Cauchy–Schwarz bound, toy computations),
`Statements.lean` (main theorems), `Theory.lean` (this entry file).
-/
