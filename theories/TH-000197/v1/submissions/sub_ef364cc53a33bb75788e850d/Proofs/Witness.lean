/-
  Concrete witnesses for TH-000197.

  TH-000197 具体见证：给出非空参数实例并计算主定理结论的具体数值，
  用于非平凡性检查（不是额外物理主张）。
-/
import Statements

open MeasureTheory
open ChemLean.Kernel

namespace EQUIPART

/-- Concrete positive physical-constants witness with all entries equal to 1
    (satisfying `R = N_A k_B` and `F = N_A e`). -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Single-mode witness: `k_B = 1`, `T = 2`, `a = 1`, bath `H_0 = 0` on
    `Unit` with Dirac measure gives canonical expectation `1`.
    单模式见证：`k_B = 1`、`T = 2`、`a = 1`、`H_0 = 0` 给出期望值 `1`。 -/
theorem witness_single_mode :
    canonicalExpectation (Measure.dirac ())
      (inverseTemperature 1 2)
      (singleModeHamiltonian (α := Unit) (fun _ => (0 : ℝ)) 1)
      (quadraticEnergyContribution (α := Unit) 1) = 1 := by
  have hZ0 : (∫ z' : Unit,
      Real.exp (-(inverseTemperature 1 2 * (fun _ : Unit => (0 : ℝ)) z'))
        ∂(Measure.dirac ())) ≠ 0 := by
    simp
  have h := canonical_single_mode_equipartition
    (α := Unit) (μ := Measure.dirac ())
    (H0 := fun _ : Unit => (0 : ℝ)) (a := 1) (kB := 1) (T := 2)
    (by norm_num) (by norm_num) (by norm_num) hZ0
  norm_num at h
  exact h

/-- Two-mode witness: `N = 2`, `k_B = 1`, `T = 2`, `a_i = 1`, `H_0 = 0` gives
    total quadratic expectation `2`.
    两模式见证：`N = 2`、`k_B = 1`、`T = 2`、`a_i = 1` 给出总期望 `2`。 -/
theorem witness_two_modes :
    multiCanonicalExpectation (Measure.dirac ()) (inverseTemperature 1 2)
      (multiModeHamiltonian (α := Unit) (N := 2) (fun _ => (0 : ℝ))
        (fun _ : Fin 2 => (1 : ℝ)))
      (multiModeQuadraticEnergy (α := Unit) (N := 2)
        (fun _ : Fin 2 => (1 : ℝ))) = 2 := by
  have hZ0 : (∫ z' : Unit,
      Real.exp (-(inverseTemperature 1 2 * (fun _ : Unit => (0 : ℝ)) z'))
        ∂(Measure.dirac ())) ≠ 0 := by
    simp
  have h := equipartition_sum_modes
    (α := Unit) (N := 2) (μ := Measure.dirac ())
    (H0 := fun _ : Unit => (0 : ℝ)) (a := fun _ : Fin 2 => (1 : ℝ))
    (kB := 1) (T := 2)
    (by intro i; norm_num) (by norm_num) (by norm_num) hZ0
  norm_num at h
  exact h

/-- Molar witness: `N = 4`, witness constants `R = 1` give
    `U_m = 600` at `T = 300` and `C_V = 2`.
    `N = 4`、`R = 1` 时 `U_m(300) = 600` 且 `C_V = 2`。 -/
theorem witness_molar_values :
    molarQuadraticInternalEnergy witnessConstants 4 300 = 600 ∧
      molarHeatCapacityCV witnessConstants 4 300 = 2 := by
  constructor
  · rw [molar_quadratic_internal_energy_eq]
    norm_num [witnessConstants]
  · rw [molar_heat_capacity_equipartition]
    norm_num [witnessConstants]

end EQUIPART
