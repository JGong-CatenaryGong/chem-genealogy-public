/-
  Concrete non-vacuity and nontriviality witnesses for TH-000239
  (EXCIMERKIN).
-/
import Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

noncomputable section

namespace EXCIMERKIN

/-- Concrete positive parameters satisfying the nondegenerate hypothesis
    `Γ = 2 ≠ 1 = k_D`. -/
theorem witness_nondegenerate_parameters :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      gamma 1 1 ≠ 1 := by
  norm_num [gamma]

/-- Concrete positive parameters satisfying the degenerate hypothesis
    `Γ = 2 = k_D`. -/
theorem witness_degenerate_parameters :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      gamma 1 1 = 2 := by
  norm_num [gamma]

/-- The full bundled nondegenerate statement is instantiated by concrete
    parameters (`N_0 = 1`, `k_M = 1`, `k_f[M] = 1`, `k_D = 1`), showing
    non-vacuity and nonemptiness. -/
theorem witness_nondegenerate_statement_holds :
    ExcimerNondegStatement 1 1 1 1 := by
  exact (dynamic_excimer_kinetics 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num [gamma])

/-- The full bundled degenerate statement is instantiated by concrete
    parameters (`N_0 = 1`, `k_M = 1`, `k_f[M] = 1`, `k_D = 2`), showing
    non-vacuity and nonemptiness. -/
theorem witness_degenerate_statement_holds :
    ExcimerDegStatement 1 1 1 2 := by
  exact (dynamic_excimer_kinetics 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [gamma])

/-- The peak time for the witness parameters is `ln 2`, which is strictly
    positive. -/
theorem witness_peak_time :
    excimerPeakTime 1 1 1 = Real.log 2 ∧ 0 < excimerPeakTime 1 1 1 := by
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  have heq : excimerPeakTime 1 1 1 = Real.log 2 := by
    unfold excimerPeakTime
    rw [hg]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Real.log_pos (by norm_num)

/-- At the peak time `ln 2`, the nondegenerate excimer population takes the
    concrete non-definitional value `1/4`. -/
theorem witness_peak_value :
    excimerPopulationNondeg 1 1 1 1 (Real.log 2) = 1 / 4 := by
  unfold excimerPopulationNondeg
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  rw [hg]
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp1 : Real.exp (-(1 * Real.log 2)) = 1 / 2 := by
    rw [show -(1 * Real.log 2) = -Real.log 2 by ring]
    rw [Real.exp_neg, hlog]
    norm_num
  have hexp1' : Real.exp (-Real.log 2) = 1 / 2 := by
    simpa using hexp1
  have hexp2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring]
    rw [Real.exp_add, hexp1']
    norm_num
  rw [hexp1, hexp2]
  norm_num

/-- The peak value is nonzero, so the nondegenerate excimer population is
    not identically zero and exhibits a genuine formation phase. -/
theorem witness_peak_value_ne_zero :
    excimerPopulationNondeg 1 1 1 1 (Real.log 2) ≠ 0 := by
  rw [witness_peak_value]
  norm_num

/-- Degenerate witness value at `t = 1`: `N_D(1) = exp(-2)`. -/
theorem witness_degenerate_value :
    excimerPopulationDeg 1 1 (gamma 1 1) 1 = Real.exp (-2) := by
  unfold excimerPopulationDeg
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  rw [hg]
  norm_num

/-- Both nondegenerate and degenerate solutions have positive unit initial
    slope `N_D'(0) = 1` at the witness parameters. -/
theorem witness_delayed_slope :
    HasDerivAt (excimerPopulationNondeg 1 1 1 1) 1 0 ∧
    HasDerivAt (excimerPopulationDeg 1 1 (gamma 1 1)) 1 0 := by
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  constructor
  · have h := hasDerivAt_excimerPopulationNondeg_zero 1 1 1 1 (by rw [hg]; norm_num)
    simpa using h
  · have h := hasDerivAt_excimerPopulationDeg_zero 1 1 (gamma 1 1)
    simpa using h

/-- The witness population strictly increases from its zero initial value to
    its peak value `1/4`, confirming a nontrivial rise-and-decay shape. -/
theorem witness_strict_rise :
    excimerPopulationNondeg 1 1 1 1 0 <
      excimerPopulationNondeg 1 1 1 1 (Real.log 2) := by
  have hz : excimerPopulationNondeg 1 1 1 1 0 = 0 :=
    excimerPopulationNondeg_zero 1 1 1 1 (by norm_num [gamma])
  rw [hz, witness_peak_value]
  norm_num

end EXCIMERKIN
