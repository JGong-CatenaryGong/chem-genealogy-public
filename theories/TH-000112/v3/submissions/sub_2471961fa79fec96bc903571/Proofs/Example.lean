import Definitions
import Mathlib.Tactic.NormNum

namespace Clausius
open ChemLean.Kernel MeasureTheory

theorem strict_cycle_example :
    let A : ThermoState := {
      T := 2, P := 1, V := 1, U := 0, H := 1, S := 0, G := 1, A := 0
      T_pos := by norm_num
      P_pos := by norm_num
      V_pos := by norm_num }
    let m : Measure ℝ := Measure.dirac 0
    let q : ℝ → ℝ := fun _ => -2
    let T : ℝ → Set.Ioi (0 : ℝ) := fun _ => ⟨2, by norm_num⟩
    Integrable (fun x => q x / (T x : ℝ)) m ∧
      entropyFlow m q T = -1 ∧ deltaS A A = 0 ∧
        production A A (entropyFlow m q T) = 1 := by
  dsimp only
  refine ⟨integrable_const _, ?_⟩
  norm_num [entropyFlow, integral_dirac, deltaS, production]

end Clausius
