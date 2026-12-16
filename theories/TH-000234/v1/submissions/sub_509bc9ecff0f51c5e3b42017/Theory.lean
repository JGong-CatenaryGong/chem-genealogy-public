import Definitions
import Statements
import Proofs

/-!
# Restriction of Intramolecular Motion by Accessible-Configuration Confinement (TH-000234)

This artifact formalizes the agent-specified hard-confinement working model:
a nuclear-configuration space `Q`, free-energy function `F : Q → ℝ`, common
reactant reference `F_R`, accessible domains `Dagg ⊆ Dsol`, and a selected
nonradiative funnel `C`. The activation barrier is
`B(D) = inf_{q ∈ D ∩ C} (F(q) - F_R)` when `D ∩ C` is nonempty, with the
convention `B(D) = +∞` when `D ∩ C = ∅`. For shared `A > 0`, `k_B > 0`,
`T > 0`, the rate is `k(D) = A exp(-B(D)/(k_B T))` for finite barriers and
`k(D) = 0` when `B(D) = +∞`.

Main declarations:

* `RIMCONF.barrier_agg_ge_sol`: if `Dagg ∩ C` is nonempty, then
  `B(Dagg) ≥ B(Dsol)`.
* `RIMCONF.barrier_finite_of_nonempty`: nonempty funnel intersections over
  accessible subdomains have finite barriers under `F(q) ≥ F_R` on `Dsol`.
* `RIMCONF.no_path_from_agg_reaches_C`: if `Dagg ∩ C = ∅`, no continuous path
  lying entirely in `Dagg` can reach `C`.
* `RIMCONF.rate_agg_le_sol`: with shared `A > 0`, `k_B > 0`, `T > 0`,
  `k(Dagg) ≤ k(Dsol)`.
* `RIMCONF.confinement_rate_le_unpacked`: the same rate inequality in raw
  set-theoretic form, unpacking `ConfinementModel`.
* `RIMCONF.rimconf_main`: bundled primary theorem combining barrier
  monotonicity, path obstruction, and the rate inequality.
* `RIMCONF.torsional_is_RIR` and `RIMCONF.vibrational_is_RIV`: torsional
  coordinates yield RIR and vibrational coordinates yield RIV.

The model does not assert that every aggregate confines coordinates, raises
barriers, or increases emission, and it excludes soft friction, electronic
coupling changes, and new emissive species. Bilingual metadata is provided in
`manifest.json` and `report.json` with paired `_zh`/`_en` fields.
-/
