import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Interface copy of TH-000236 (version 1) — right
Source theory: Non-CI Vibronic Relaxation and Franck–Condon-Weighted Nonradiative Rates / 非CI振动弛豫与Franck–Condon加权非辐射速率
Accepted submission: `sub_899d1c38091182c64c2cee15`; repo path: `theories/TH-000236/v1/submissions/sub_899d1c38091182c64c2cee15`; repo commit: `c9f4d58c73621035e1f7d12154083381448f2a35`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained. See `Proofs/LeftInterface.lean` /
`Proofs/RightInterface.lean` in the relation discipline.
-/


/-! ### Copied from `Definitions.lean` (verbatim declarations) -/

/-
  Definitions for TH-000236 (NCVR): Non-CI Vibronic Relaxation and
  Franck–Condon-Weighted Nonradiative Rates.

  Weak-coupling golden-rule model:
    k_nr = γ |V|² W,
    W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE),
  with finite vibronic index sets, populations p_μ ≥ 0, vibrational overlaps
  θ_{μν}, and nonnegative broadened final-state densities F_{μν}.
  The model structure carries no conical-intersection coordinate or trajectory.
-/

noncomputable section

open scoped BigOperators

namespace NCVR

/-- Squared modulus for a real-valued amplitude or overlap: `absSq x = x^2`. -/
def absSq (x : ℝ) : ℝ := x ^ 2

/-- Static data of the weak-coupling golden-rule vibronic model.

    `population i` is the initial vibronic population `p_i ≥ 0`, `overlap i j`
    is the vibrational overlap `θ_{ij}`, and `density i j deltaE` is the
    nonnegative broadened final-state density `F_{ij}(ΔE)` evaluated at the
    energy gap `deltaE`. The structure contains no conical-intersection
    coordinate, coupling or trajectory datum. -/
structure VibronicDensity (ι κ : Type*) [Fintype ι] [Fintype κ] where
  deltaE : ℝ
  population : ι → ℝ
  population_nonneg : ∀ i, 0 ≤ population i
  overlap : ι → κ → ℝ
  density : ι → κ → ℝ → ℝ
  density_nonneg_at : ∀ i j, 0 ≤ density i j deltaE

/-- Franck–Condon-weighted final-state density
    `W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE)`. -/
noncomputable def fcWeightedDensity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VibronicDensity ι κ) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    M.population i * absSq (M.overlap i j) * M.density i j M.deltaE

/-- Weak-coupling golden-rule nonradiative rate `k_nr = γ |V|² W`. -/
def nonradiativeRate (gamma V W : ℝ) : ℝ :=
  gamma * absSq V * W

/-- Fluorescence quantum yield of competing radiative and nonradiative
    channels, `Φ = k_r / (k_r + k_nr)`. -/
noncomputable def quantumYield (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/-- A golden-rule environment packages the stated prefactor `gamma`, the
    electronic coupling `V`, and a Franck–Condon density model. -/
structure GoldenRuleEnvironment (ι κ : Type*) [Fintype ι] [Fintype κ] where
  gamma : ℝ
  coupling : ℝ
  density : VibronicDensity ι κ

/-- Nonradiative rate of a golden-rule environment:
    `environmentRate E = gamma |V|² W`. -/
noncomputable def environmentRate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) : ℝ :=
  nonradiativeRate E.gamma E.coupling (fcWeightedDensity E.density)

/-- Quantum yield of a golden-rule environment for a shared radiative rate
    `kr`: `environmentYield E kr = k_r / (k_r + k_nr)`. -/
noncomputable def environmentYield {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (kr : ℝ) : ℝ :=
  quantumYield kr (environmentRate E)

/-- Unit and reference-state convention for the weak-coupling non-CI vibronic
    relaxation model. -/
def ncvrConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "k_nr, γ, V, W, θ, p, F, ΔE, k_r, Φ"
  unit := "coherent units: rates k_nr and k_r in s⁻¹; γ is the stated constant prefactor absorbing ℏ and unit conventions; θ and p dimensionless; ΔE an energy; F(ΔE) a nonnegative broadened density of final vibronic states per unit energy"
  reference := "weak-coupling golden-rule vibronic model with no conical-intersection coordinate or trajectory; no thermodynamic reference state"

end NCVR


/-! ### Copied from `Proofs/Basic.lean` (verbatim declarations) -/

/-
  Basic algebraic and order lemmas for TH-000236 (NCVR).
-/

noncomputable section

open scoped BigOperators

namespace NCVR

lemma absSq_nonneg (x : ℝ) : 0 ≤ absSq x := by
  unfold absSq
  exact sq_nonneg x

lemma absSq_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < absSq x := by
  unfold absSq
  exact sq_pos_of_ne_zero hx

lemma fcWeightedDensity_nonnegative_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VibronicDensity ι κ) : 0 ≤ fcWeightedDensity M := by
  unfold fcWeightedDensity
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg
    (mul_nonneg (M.population_nonneg i) (absSq_nonneg (M.overlap i j)))
    (M.density_nonneg_at i j)

lemma nonradiativeRate_nonnegative_aux {gamma V W : ℝ}
    (hgamma : 0 ≤ gamma) (hW : 0 ≤ W) :
    0 ≤ nonradiativeRate gamma V W := by
  unfold nonradiativeRate
  exact mul_nonneg (mul_nonneg hgamma (absSq_nonneg V)) hW

lemma nonradiativeRate_positive_aux {gamma V W : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0) (hW : 0 < W) :
    0 < nonradiativeRate gamma V W := by
  unfold nonradiativeRate
  exact mul_pos (mul_pos hgamma (absSq_pos_of_ne_zero hV)) hW

lemma nonradiativeRate_lt_aux {gamma V Wagg Wsol : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0) (hWagg : 0 ≤ Wagg)
    (hWlt : Wagg < Wsol) :
    nonradiativeRate gamma V Wagg < nonradiativeRate gamma V Wsol := by
  have _ := hWagg
  unfold nonradiativeRate
  exact mul_lt_mul_of_pos_left hWlt
    (mul_pos hgamma (absSq_pos_of_ne_zero hV))

lemma quantumYield_gt_aux {kr knr_agg knr_sol : ℝ}
    (hkr : 0 < kr) (hknr_agg : 0 ≤ knr_agg) (hlt : knr_agg < knr_sol) :
    quantumYield kr knr_sol < quantumYield kr knr_agg := by
  unfold quantumYield
  apply div_lt_div_of_pos_left hkr
  · exact add_pos_of_pos_of_nonneg hkr hknr_agg
  · linarith

lemma environmentRate_nonnegative_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (hgamma : 0 ≤ E.gamma) :
    0 ≤ environmentRate E := by
  unfold environmentRate
  exact nonradiativeRate_nonnegative_aux hgamma
    (fcWeightedDensity_nonnegative_aux E.density)

lemma environmentRate_positive_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (hgamma : 0 < E.gamma)
    (hV : E.coupling ≠ 0) (hW : 0 < fcWeightedDensity E.density) :
    0 < environmentRate E := by
  unfold environmentRate
  exact nonradiativeRate_positive_aux hgamma hV hW

lemma environmentRate_lt_aux
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    (hgamma_eq : Eagg.gamma = Esol.gamma) (hgamma : 0 < Eagg.gamma)
    (hV_eq : Eagg.coupling = Esol.coupling) (hV : Eagg.coupling ≠ 0)
    (hWagg : 0 ≤ fcWeightedDensity Eagg.density)
    (hWlt : fcWeightedDensity Eagg.density < fcWeightedDensity Esol.density) :
    environmentRate Eagg < environmentRate Esol := by
  rw [hgamma_eq] at hgamma
  rw [hV_eq] at hV
  unfold environmentRate
  rw [hgamma_eq, hV_eq]
  exact nonradiativeRate_lt_aux hgamma hV hWagg hWlt

lemma environmentYield_gt_aux
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    {kr : ℝ} (hkr : 0 < kr) (hagg_nonneg : 0 ≤ environmentRate Eagg)
    (hlt : environmentRate Eagg < environmentRate Esol) :
    environmentYield Esol kr < environmentYield Eagg kr := by
  unfold environmentYield
  exact quantumYield_gt_aux hkr hagg_nonneg hlt

end NCVR


/-! ### Copied from `Statements.lean` (verbatim declarations) -/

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


/-! ### Copied from `Proofs/Witness.lean` (verbatim declarations) -/

/-
  Concrete non-vacuity and nontriviality witnesses for TH-000236 (NCVR).
-/

noncomputable section

open scoped BigOperators

namespace NCVR

/-- Aggregated-environment witness density: one initial and one final vibronic
    state with `p = 1/4`, `θ = 1/2`, `F = 1`, giving `W = 1/16`. -/
def witnessAggDensity : VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 1
  population := fun _ => (1 : ℝ) / 4
  population_nonneg := by intro i; norm_num
  overlap := fun _ _ => (1 : ℝ) / 2
  density := fun _ _ _ => 1
  density_nonneg_at := by intro i j; norm_num

/-- Solution-environment witness density: same populations and overlap as
    `witnessAggDensity`, but `F = 2`, giving `W = 1/8 > 1/16`. -/
def witnessSolDensity : VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 1
  population := fun _ => (1 : ℝ) / 4
  population_nonneg := by intro i; norm_num
  overlap := fun _ _ => (1 : ℝ) / 2
  density := fun _ _ _ => 2
  density_nonneg_at := by intro i j; norm_num

/-- Zero-density witness with `F = 0`, giving `W = 0`; shows the strict
    hypothesis `W > 0` is needed for strict positivity. -/
def witnessZeroDensity : VibronicDensity (Fin 1) (Fin 1) where
  deltaE := 1
  population := fun _ => 1
  population_nonneg := by intro i; norm_num
  overlap := fun _ _ => 1
  density := fun _ _ _ => 0
  density_nonneg_at := by intro i j; norm_num

/-- Aggregated golden-rule environment witness with `γ = 1`, `V = 1`. -/
def witnessAggEnv : GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := witnessAggDensity

/-- Solution golden-rule environment witness with `γ = 1`, `V = 1`. -/
def witnessSolEnv : GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := witnessSolDensity

theorem witness_agg_W_value :
    fcWeightedDensity witnessAggDensity = (1 : ℝ) / 16 := by
  simp [fcWeightedDensity, witnessAggDensity, absSq]
  norm_num

theorem witness_sol_W_value :
    fcWeightedDensity witnessSolDensity = (1 : ℝ) / 8 := by
  simp [fcWeightedDensity, witnessSolDensity, absSq]
  norm_num

theorem witness_zero_W_value :
    fcWeightedDensity witnessZeroDensity = 0 := by
  simp [fcWeightedDensity, witnessZeroDensity, absSq]

theorem witness_agg_W_pos : 0 < fcWeightedDensity witnessAggDensity := by
  rw [witness_agg_W_value]
  norm_num

theorem witness_strict_density_order :
    fcWeightedDensity witnessAggDensity <
      fcWeightedDensity witnessSolDensity := by
  rw [witness_agg_W_value, witness_sol_W_value]
  norm_num

theorem witness_rate_positivity :
    0 < nonradiativeRate 1 1 (fcWeightedDensity witnessAggDensity) := by
  apply nonradiativeRate_positive
  · norm_num
  · norm_num
  · exact witness_agg_W_pos

theorem witness_rate_strict_order :
    nonradiativeRate 1 1 (fcWeightedDensity witnessAggDensity) <
      nonradiativeRate 1 1 (fcWeightedDensity witnessSolDensity) := by
  apply nonradiativeRate_aggregation_lt
  · norm_num
  · norm_num
  · exact le_of_lt witness_agg_W_pos
  · exact witness_strict_density_order

theorem witness_env_rate_values :
    environmentRate witnessAggEnv = (1 : ℝ) / 16 ∧
    environmentRate witnessSolEnv = (1 : ℝ) / 8 := by
  constructor
  · unfold environmentRate
    dsimp [witnessAggEnv]
    rw [witness_agg_W_value]
    norm_num [nonradiativeRate, absSq]
  · unfold environmentRate
    dsimp [witnessSolEnv]
    rw [witness_sol_W_value]
    norm_num [nonradiativeRate, absSq]

theorem witness_yield_values :
    quantumYield 1 ((1 : ℝ) / 16) = (16 : ℝ) / 17 ∧
    quantumYield 1 ((1 : ℝ) / 8) = (8 : ℝ) / 9 := by
  constructor
  · unfold quantumYield
    norm_num
  · unfold quantumYield
    norm_num

theorem witness_yield_increase :
    quantumYield 1 (nonradiativeRate 1 1 (fcWeightedDensity witnessSolDensity)) <
      quantumYield 1 (nonradiativeRate 1 1 (fcWeightedDensity witnessAggDensity)) := by
  apply quantumYield_increases
  · norm_num
  · exact nonradiativeRate_nonnegative_aux (by norm_num) (le_of_lt witness_agg_W_pos)
  · exact witness_rate_strict_order

theorem witness_environment_aggregation_gt :
    environmentYield witnessSolEnv 1 < environmentYield witnessAggEnv 1 := by
  apply environmentYield_aggregation_gt witnessAggEnv witnessSolEnv
  · norm_num
  · rw [witness_env_rate_values.1]
    norm_num
  · rw [witness_env_rate_values.1, witness_env_rate_values.2]
    norm_num

theorem witness_primary_holds :
    (0 : ℝ) < nonradiativeRate 1 1 ((1 : ℝ) / 8) ∧
    nonradiativeRate 1 1 ((1 : ℝ) / 16) <
      nonradiativeRate 1 1 ((1 : ℝ) / 8) ∧
    quantumYield 1 (nonradiativeRate 1 1 ((1 : ℝ) / 8)) <
      quantumYield 1 (nonradiativeRate 1 1 ((1 : ℝ) / 16)) := by
  apply goldenRuleRateRelations 1 1 ((1 : ℝ) / 16) ((1 : ℝ) / 8) 1
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem witness_strict_inequality_value :
    quantumYield 1 ((1 : ℝ) / 8) < quantumYield 1 ((1 : ℝ) / 16) := by
  rw [witness_yield_values.1, witness_yield_values.2]
  norm_num

end NCVR
