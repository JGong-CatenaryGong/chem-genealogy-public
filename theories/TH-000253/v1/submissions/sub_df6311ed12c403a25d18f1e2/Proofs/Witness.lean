/-
Concrete non-vacuity witnesses for TH-000253.

The choice `γ = log 2` gives `P_dia = 1/2`, `p = 1/2`, `S_n = 2^{-n}`, and
with attempt rate `ν = 2` gives `k_f = 1` and `τ_f = 1`.  These are exact
values, so the population-level summary is not vacuous.  The choice
`ν_agg = 1 < ν_sol = 2` with the same `γ` gives `k_{f,agg} = 1/2 < 1 = k_{f,sol}`.
-/
import Statements
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

namespace AIEDYN

open Real

noncomputable section

/-- `log 2` is positive. -/
theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- At `γ = log 2`, the reference-diabatic probability is exactly `1/2`. -/
theorem pdia_log_two : pdia (Real.log 2) = (1 : ℝ) / 2 := by
  unfold pdia
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- At `γ = log 2`, the selected funnel-passage probability is exactly `1/2`. -/
theorem passageProb_log_two : passageProb (Real.log 2) = (1 : ℝ) / 2 := by
  unfold passageProb
  rw [pdia_log_two]
  norm_num

/-- At `γ = log 2`, the mean number of attempts is exactly `2`. -/
theorem meanAttempts_log_two : meanAttempts (Real.log 2) = 2 := by
  rw [meanAttempts_eq_inv log_two_pos, passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 1`, the effective hazard is exactly `1/2`. -/
theorem funnelHazard_one_log_two : funnelHazard 1 (Real.log 2) = (1 : ℝ) / 2 := by
  unfold funnelHazard
  rw [passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 2`, the effective hazard is exactly `1`. -/
theorem funnelHazard_two_log_two : funnelHazard 2 (Real.log 2) = 1 := by
  unfold funnelHazard
  rw [passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 2`, the mean first-passage time is exactly `1`. -/
theorem meanFirstPassageTime_two_log_two :
    meanFirstPassageTime 2 (Real.log 2) = 1 := by
  unfold meanFirstPassageTime
  rw [funnelHazard_two_log_two]
  norm_num

/-- The aggregated environment with `ν = 1` has the smaller hazard than the
solution environment with `ν = 2` at the common `γ = log 2`. -/
theorem witness_hazard_order :
    funnelHazard 1 (Real.log 2) < funnelHazard 2 (Real.log 2) := by
  rw [funnelHazard_one_log_two, funnelHazard_two_log_two]
  norm_num

/-- After three attempts at `γ = log 2`, the survival probability is `1/8`. -/
theorem survivalAfter_log_two_three :
    survivalAfter (Real.log 2) 3 = (1 : ℝ) / 8 := by
  unfold survivalAfter
  rw [pdia_log_two]
  norm_num

/-- After three attempts at `γ = log 2`, the cumulative passage probability is
`7/8`. -/
theorem cumulativePassage_log_two_three :
    cumulativePassage (Real.log 2) 3 = (7 : ℝ) / 8 := by
  unfold cumulativePassage
  rw [survivalAfter_log_two_three]
  norm_num

/-- A concrete positive Landau–Zener exponent: `V = ħ = α = 1` gives `γ = 2π`. -/
theorem witness_gammaOf_value : gammaOf (1 : ℝ) 1 1 = 2 * Real.pi := by
  unfold gammaOf
  norm_num

/-- The concrete Landau–Zener exponent `2π` is positive. -/
theorem witness_gammaOf_pos : 0 < gammaOf (1 : ℝ) 1 1 := by
  rw [witness_gammaOf_value]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- At time `t = 0`, Poisson thinning returns the initial survival `1`. -/
theorem witness_poissonNoPassage_zero :
    poissonNoPassage 2 (Real.log 2) 0 = 1 := by
  rw [poissonNoPassage_eq_survivalTime (nu := 2) (t := 0) log_two_pos,
    survivalTime_zero]

/-- The time integral of the survival function at `γ = log 2`, `ν = 2` equals
the mean first-passage time `1`. -/
theorem witness_survivalTime_integral :
    ∫ t in Set.Ioi (0 : ℝ), survivalTime 2 (Real.log 2) t = 1 := by
  rw [survivalTime_integral_eq_meanFirstPassageTime (nu := 2) (gamma := Real.log 2)
      (by norm_num) log_two_pos, meanFirstPassageTime_two_log_two]

end

end AIEDYN
