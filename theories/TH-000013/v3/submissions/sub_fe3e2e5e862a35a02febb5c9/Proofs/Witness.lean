/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Witness module: a concrete two-window, two-point normalized WHAM
  solution.  It shows that the structure `WhamSolution` is inhabited by a
  nonconstant probability density, so the normalization theorem is not
  vacuous.  This is an explicit finite witness, not a convergence theorem.

  Grid `[-1, 1]`, windows centred at `-1` and `+1` with equal force
  constant `log 3 / 2`, both with sample count `35`.  The reconstructed
  density is `(2/3, 1/3)` and the window offsets are `log (9/7)` and
  `log (9/5)`.  The two bias-only denominators are `66` and `78`.
-/
import Definitions
import Proofs.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace WHAM

/-! ## Witness data -/

/-- The bias force constant of the witness, `k = log 3 / 2`. -/
def witnessK : ℝ := Real.log 3 / 2

/-- The bias force constant is positive. -/
theorem witnessK_pos : 0 < witnessK := by
  unfold witnessK
  have h : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- First witness window, centred at `-1`. -/
def witnessW1 : Window where
  id := 1
  center := -1
  forceConstant := witnessK
  count := 35
  hForce := witnessK_pos
  hCount := by norm_num
  histogram := fun x => if x = -1 then 30 else if x = 1 then 5 else 0
  histogramNonneg := by
    intro x
    split_ifs <;> norm_num

/-- Second witness window, centred at `+1`. -/
def witnessW2 : Window where
  id := 2
  center := 1
  forceConstant := witnessK
  count := 35
  hForce := witnessK_pos
  hCount := by norm_num
  histogram := fun x => if x = -1 then 14 else if x = 1 then 21 else 0
  histogramNonneg := by
    intro x
    split_ifs <;> norm_num

/-- The two witness windows. -/
def witnessWindows : List Window := [witnessW1, witnessW2]

/-- The witness grid. -/
def witnessGrid : List ℝ := [-1, 1]

/-- The witness window free-energy offsets. -/
def witnessF : Nat → ℝ :=
  fun n => if n = 1 then Real.log (9 / 7) else if n = 2 then Real.log (9 / 5) else 0

/-- The reconstructed witness density. -/
def witnessPmf : ℝ → ℝ :=
  fun x => if x = -1 then 2 / 3 else if x = 1 then 1 / 3 else 0

/-! ## Bias values -/

/-- The first bias at the left grid point is zero. -/
theorem witnessW1_bias_left : biasEnergy witnessW1 (-1) = 0 := by
  unfold biasEnergy witnessW1 witnessK
  ring

/-- The first bias at the right grid point is `log 3`. -/
theorem witnessW1_bias_right : biasEnergy witnessW1 1 = Real.log 3 := by
  unfold biasEnergy witnessW1 witnessK
  ring

/-- The second bias at the left grid point is `log 3`. -/
theorem witnessW2_bias_left : biasEnergy witnessW2 (-1) = Real.log 3 := by
  unfold biasEnergy witnessW2 witnessK
  ring

/-- The second bias at the right grid point is zero. -/
theorem witnessW2_bias_right : biasEnergy witnessW2 1 = 0 := by
  unfold biasEnergy witnessW2 witnessK
  ring

/-- The witness offset of the first window. -/
theorem witnessF_one : witnessF 1 = Real.log (9 / 7) := by
  simp [witnessF]

/-- The witness offset of the second window. -/
theorem witnessF_two : witnessF 2 = Real.log (9 / 5) := by
  simp [witnessF]

/-- The witness offset applied to the first window id. -/
theorem witnessF_w1 : witnessF witnessW1.id = Real.log (9 / 7) := by
  simp [witnessF, witnessW1]

/-- The witness offset applied to the second window id. -/
theorem witnessF_w2 : witnessF witnessW2.id = Real.log (9 / 5) := by
  simp [witnessF, witnessW2]

/-! ## The binned WHAM equations at the witness values -/

/-- The bias-only denominator at the left grid point is 66. -/
theorem witness_denominator_left :
    denominator realExpLaw 1 witnessF witnessWindows (-1) = 66 := by
  simp only [denominator, witnessWindows, sumMap, realExpLaw]
  rw [witnessW1_bias_left, witnessW2_bias_left, witnessF_w1, witnessF_w2]
  norm_num [witnessW1, witnessW2]
  simp [Real.exp_sub, Real.exp_log]
  norm_num

/-- The bias-only denominator at the right grid point is 78. -/
theorem witness_denominator_right :
    denominator realExpLaw 1 witnessF witnessWindows 1 = 78 := by
  simp only [denominator, witnessWindows, sumMap, realExpLaw]
  rw [witnessW1_bias_right, witnessW2_bias_right, witnessF_w1, witnessF_w2]
  norm_num [witnessW1, witnessW2]
  simp [Real.exp_sub, Real.exp_log]
  norm_num

/-- The bias-only denominator at the left grid point for the literal
  two-element window list. -/
theorem witness_denominator_left_list :
    denominator realExpLaw 1 witnessF [witnessW1, witnessW2] (-1) = 66 := by
  simpa [witnessWindows] using witness_denominator_left

/-- The bias-only denominator at the right grid point for the literal
  two-element window list. -/
theorem witness_denominator_right_list :
    denominator realExpLaw 1 witnessF [witnessW1, witnessW2] 1 = 78 := by
  simpa [witnessWindows] using witness_denominator_right

/-- The first-window second WHAM equation at the witness values. -/
theorem witness_fEquation_one :
    Real.exp (-(1 * witnessF 1)) =
      gridIntegral witnessGrid
        (fun x => Real.exp (-(1 * biasEnergy witnessW1 x)) * witnessPmf x) := by
  rw [witnessF_one]
  simp [gridIntegral, witnessGrid, witnessPmf, witnessW1_bias_left,
    witnessW1_bias_right, Real.exp_neg, Real.exp_log]
  norm_num

/-- The second-window second WHAM equation at the witness values. -/
theorem witness_fEquation_two :
    Real.exp (-(1 * witnessF 2)) =
      gridIntegral witnessGrid
        (fun x => Real.exp (-(1 * biasEnergy witnessW2 x)) * witnessPmf x) := by
  rw [witnessF_two]
  simp [gridIntegral, witnessGrid, witnessPmf, witnessW2_bias_left,
    witnessW2_bias_right, Real.exp_neg, Real.exp_log]
  norm_num

/-- The first WHAM equation at the left grid point. -/
theorem witness_pmfEquation_left :
    witnessPmf (-1) = histogramSum witnessWindows (-1) /
      denominator realExpLaw 1 witnessF witnessWindows (-1) := by
  simp only [histogramSum, sumMap, witnessWindows, witnessPmf]
  rw [witness_denominator_left_list]
  norm_num [witnessW1, witnessW2]

/-- The first WHAM equation at the right grid point. -/
theorem witness_pmfEquation_right :
    witnessPmf 1 = histogramSum witnessWindows 1 /
      denominator realExpLaw 1 witnessF witnessWindows 1 := by
  simp only [histogramSum, sumMap, witnessWindows, witnessPmf]
  rw [witness_denominator_right_list]
  norm_num [witnessW1, witnessW2]

/-- The witness satisfies the normalized finite-grid WHAM structure.
  This is an explicit finite witness, not a convergence theorem. -/
def witnessSolution : WhamSolution realExpLaw 1 witnessGrid witnessWindows where
  pmf := witnessPmf
  f := witnessF
  pmfEquation := by
    intro x hx
    simp only [witnessGrid, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact witness_pmfEquation_left
    · exact witness_pmfEquation_right
  fEquation := by
    intro w hw
    simp only [witnessWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact witness_fEquation_one
    · exact witness_fEquation_two
  denominatorNonzero := fun x =>
    denominator_ne_zero realExpLaw 1 witnessF witnessWindows (by simp [witnessWindows]) x
  normalization := by
    simp [gridIntegral, witnessGrid, witnessPmf]
    norm_num
  pmfNonneg := by
    intro x hx
    simp only [witnessGrid, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [witnessPmf]

/-- The normalized witness solution has total mass one. -/
theorem witnessSolution_normalization :
    gridIntegral witnessGrid witnessSolution.pmf = 1 :=
  witnessSolution.normalization

/-- The witness density is not constant on the grid. -/
theorem witnessPmf_not_constant :
    witnessPmf (-1) ≠ witnessPmf 1 := by
  norm_num [witnessPmf]

/-! ## Non-vacuity of the gauge statement -/

/-- At `C = 0` the rescaled witness density still has unit mass. -/
theorem witness_gauge_zero_mass :
    gridIntegral witnessGrid
      (rescaledPmf realExpLaw 1 0 witnessSolution.pmf) = 1 := by
  change gridIntegral witnessGrid
    (rescaledPmf realExpLaw 1 0 witnessPmf) = 1
  simp [rescaledPmf, realExpLaw, gridIntegral, witnessGrid, witnessPmf]
  norm_num

/-- At `C = 1` the rescaled witness density has mass `exp (-1) ≠ 1`. -/
theorem witness_gauge_one_mass_ne_one :
    gridIntegral witnessGrid
      (rescaledPmf realExpLaw 1 1 witnessSolution.pmf) ≠ 1 := by
  change gridIntegral witnessGrid
    (rescaledPmf realExpLaw 1 1 witnessPmf) ≠ 1
  have hmass :
      gridIntegral witnessGrid (rescaledPmf realExpLaw 1 1 witnessPmf) =
        Real.exp (-1) := by
    simp [rescaledPmf, realExpLaw, gridIntegral, witnessGrid, witnessPmf]
    norm_num
    ring
  rw [hmass]
  intro h
  have harg : (-1 : ℝ) = 0 := (Real.exp_eq_one_iff (-1)).mp h
  norm_num at harg

end WHAM
