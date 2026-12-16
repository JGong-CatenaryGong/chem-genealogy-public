/-
  Main statements for TH-000236 (NCVR): Non-CI Vibronic Relaxation and
  Franck–Condon-Weighted Nonradiative Rates.

  The statements formalize the weak-coupling golden-rule relations
    k_nr = γ |V|² W,  W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE),
    Φ = k_r / (k_r + k_nr),
  including strict positivity without any conical intersection, the
  aggregation-induced decrease of k_nr under shared γ and V, and the
  consequent increase of Φ under a shared positive radiative rate.
-/
import Proofs.Basic

noncomputable section

open scoped BigOperators

namespace NCVR

/-- The Franck–Condon-weighted final-state density `W` is nonnegative for
    every model with `p_μ ≥ 0`, real overlaps `θ_{μν}` and nonnegative
    broadened densities `F_{μν}(ΔE)`. -/
theorem fcWeightedDensity_nonnegative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VibronicDensity ι κ) : 0 ≤ fcWeightedDensity M :=
  fcWeightedDensity_nonnegative_aux M

/-- If `γ > 0`, `V ≠ 0` and `W > 0`, then `k_nr = γ |V|² W > 0`.
    No conical-intersection assumption or datum is used. -/
theorem nonradiativeRate_positive {gamma V W : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0) (hW : 0 < W) :
    0 < nonradiativeRate gamma V W :=
  nonradiativeRate_positive_aux hgamma hV hW

/-- Positivity of the nonradiative rate for a golden-rule environment:
    if `γ > 0`, the electronic coupling `V ≠ 0`, and the environment's
    Franck–Condon-weighted density is positive, then `k_nr > 0`.

    The environment structure contains no conical-intersection coordinate,
    coupling or trajectory term, so this statement is the model-level
    "no conical intersection required" positivity result. -/
theorem environmentRate_positive_noCI {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (hgamma : 0 < E.gamma)
    (hV : E.coupling ≠ 0) (hW : 0 < fcWeightedDensity E.density) :
    0 < environmentRate E :=
  environmentRate_positive_aux E hgamma hV hW

/-- Two environments sharing `γ > 0` and the same nonzero coupling `V ≠ 0`,
    with `0 ≤ W_agg < W_sol`, satisfy `k_nr,agg < k_nr,sol`. -/
theorem nonradiativeRate_aggregation_lt {gamma V Wagg Wsol : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0)
    (hWagg : 0 ≤ Wagg) (hWlt : Wagg < Wsol) :
    nonradiativeRate gamma V Wagg < nonradiativeRate gamma V Wsol :=
  nonradiativeRate_lt_aux hgamma hV hWagg hWlt

/-- Environment-level aggregation comparison: two environments sharing the
    prefactor `γ > 0` and the same nonzero coupling `V ≠ 0` satisfy
    `k_nr,agg < k_nr,sol` whenever `0 ≤ W_agg < W_sol`. -/
theorem environmentRate_aggregation_lt
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    (hgamma_eq : Eagg.gamma = Esol.gamma) (hgamma : 0 < Eagg.gamma)
    (hV_eq : Eagg.coupling = Esol.coupling) (hV : Eagg.coupling ≠ 0)
    (hWagg : 0 ≤ fcWeightedDensity Eagg.density)
    (hWlt : fcWeightedDensity Eagg.density < fcWeightedDensity Esol.density) :
    environmentRate Eagg < environmentRate Esol :=
  environmentRate_lt_aux Eagg Esol hgamma_eq hgamma hV_eq hV hWagg hWlt

/-- With a shared radiative rate `k_r > 0`, any decrease of the nonradiative
    rate from `k_nr,sol` to `k_nr,agg` increases the quantum yield:
    `Φ_sol < Φ_agg`. -/
theorem quantumYield_increases {kr knr_agg knr_sol : ℝ}
    (hkr : 0 < kr) (hknr_agg : 0 ≤ knr_agg) (hlt : knr_agg < knr_sol) :
    quantumYield kr knr_sol < quantumYield kr knr_agg :=
  quantumYield_gt_aux hkr hknr_agg hlt

/-- Environment-level quantum-yield increase under aggregation: for shared
    `k_r > 0`, the environment with smaller nonradiative rate has larger
    quantum yield. -/
theorem environmentYield_aggregation_gt
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    {kr : ℝ} (hkr : 0 < kr)
    (hagg_nonneg : 0 ≤ environmentRate Eagg)
    (hlt : environmentRate Eagg < environmentRate Esol) :
    environmentYield Esol kr < environmentYield Eagg kr :=
  environmentYield_gt_aux Eagg Esol hkr hagg_nonneg hlt

/-- **Primary theorem.** Weak-coupling golden-rule rate relations for
    non-CI vibronic relaxation.

    Given `γ > 0`, nonzero electronic coupling `V ≠ 0`, Franck–Condon-weighted
    densities with `0 ≤ W_agg < W_sol` (in particular `W_sol > 0`), and a
    shared radiative rate `k_r > 0`:

    * `k_nr,sol = γ |V|² W_sol > 0`, already in the absence of any conical
      intersection;
    * `k_nr,agg = γ |V|² W_agg < γ |V|² W_sol = k_nr,sol`;
    * `Φ_sol = k_r/(k_r + k_nr,sol) < k_r/(k_r + k_nr,agg) = Φ_agg`, so the
      quantum yield increases when aggregation lowers `W`.

    The model does not derive how aggregation changes `W`; strong-coupling
    dynamics, CI-specific trajectories and non-Condon radiative enhancement are
    excluded. -/
theorem goldenRuleRateRelations
    (gamma V Wagg Wsol kr : ℝ)
    (hgamma : 0 < gamma) (hV : V ≠ 0)
    (hWagg : 0 ≤ Wagg) (hWsol : 0 < Wsol)
    (hWlt : Wagg < Wsol) (hkr : 0 < kr) :
    0 < nonradiativeRate gamma V Wsol ∧
    nonradiativeRate gamma V Wagg < nonradiativeRate gamma V Wsol ∧
    quantumYield kr (nonradiativeRate gamma V Wsol) <
      quantumYield kr (nonradiativeRate gamma V Wagg) := by
  have hsol_pos : 0 < nonradiativeRate gamma V Wsol :=
    nonradiativeRate_positive hgamma hV hWsol
  have hlt : nonradiativeRate gamma V Wagg <
      nonradiativeRate gamma V Wsol :=
    nonradiativeRate_aggregation_lt hgamma hV hWagg hWlt
  have hagg_nonneg : 0 ≤ nonradiativeRate gamma V Wagg :=
    nonradiativeRate_nonnegative_aux (le_of_lt hgamma) hWagg
  have hyield : quantumYield kr (nonradiativeRate gamma V Wsol) <
      quantumYield kr (nonradiativeRate gamma V Wagg) :=
    quantumYield_increases hkr hagg_nonneg hlt
  exact ⟨hsol_pos, hlt, hyield⟩

end NCVR
