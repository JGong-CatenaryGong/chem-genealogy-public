/-
  Concrete non-vacuity and nontriviality witnesses for TH-000236 (NCVR).
-/
import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
