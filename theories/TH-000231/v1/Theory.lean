import Definitions
import Statements
import Proofs

/-!
# Measurement-Corrected Operational Definition of Aggregation-Induced Emission (TH-000231)

This artifact formalizes the multiplicative measurement model for comparative
photoluminescence. For states `State.ref` and `State.agg`:

* `B s > 0`: absorbed excitation photons during a matched acquisition;
* `Phi s ∈ (0,1)`: emitted photons per absorbed photon (corrected quantum yield);
* `g s > 0`: joint transmission, collection and detection factor;
* `observedSignal M s = g s * B s * Phi s`.

The combined gain product is `gain M s = g s * B s`. Scattering, inner-filter,
reabsorption and geometry effects enter `g s` only through the explicit
multiplicative idealization recorded by `jointFactor`.

Main declarations:

* `AIEOBS.ratio_identity`: `I_agg / I_ref = (g_agg B_agg Φ_agg)/(g_ref B_ref Φ_ref)`.
* `AIEOBS.calibrated_ratio_identity`: if `g_agg B_agg = g_ref B_ref`, then
  `I_agg / I_ref = Φ_agg / Φ_ref`.
* `AIEOBS.calibrated_iff_intrinsic`: if `g_agg B_agg = g_ref B_ref`, then
  `I_agg > I_ref ↔ Φ_agg > Φ_ref`.
* `AIEOBS.uncalibrated_threshold_implies_observed`: without calibration,
  `g_agg B_agg > g_ref B_ref Φ_ref / Φ_agg` implies `I_agg > I_ref`.
* `AIEOBS.uncalibrated_inflation`: for any model with `Φ_agg ≤ Φ_ref`, there is
  an uncalibrated model with the same corrected yields and reference side where
  `I_agg > I_ref` while intrinsic AIE enhancement fails.
* `AIEOBS.aieobs_main`: bundled primary theorem combining the ratio identity,
  the calibrated equivalence, the threshold rule, and the uncalibrated
  construction.
* `AIEOBS.observation_label_AIE_tag`, `AIEOBS.observation_label_AIEE_tag`,
  `AIEOBS.observation_label_ACQ_tag`: AIE, AIEE and ACQ are observation labels.

No universal brightness threshold or chemical mechanism is asserted. Bilingual
metadata is provided in `manifest.json` and `report.json` with paired
`_zh`/`_en` fields.
-/
