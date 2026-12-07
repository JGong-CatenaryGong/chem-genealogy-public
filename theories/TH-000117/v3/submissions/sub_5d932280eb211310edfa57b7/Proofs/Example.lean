import Statements
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

namespace GHelm
open ChemLean.Kernel

theorem nonzero_example :
    HasDerivAt (fun t : ℝ => (8 - t) / t) (-2) 2 ∧
    HasDerivAt (fun t : ℝ => (4 - t) / t) (-1) 2 := by
  let z : ThermoState := {
    T := 2, P := 2, V := 2, U := 4, H := 8, S := 1, G := 6, A := 2
    T_pos := by norm_num
    P_pos := by norm_num
    V_pos := by norm_num }
  let G : ℝ → Unit → ℝ → ℝ := fun _ _ t => 8 - t
  let F : ℝ → Unit → ℝ → ℝ := fun _ _ t => 4 - t
  have pot : ThermodynamicPotentials z := by constructor <;> norm_num [z]
  have h := gibbs_helmholtz z () G F pot
    (by norm_num [temperatureSlice, G, z]) (by norm_num [temperatureSlice, F, z])
    (HasDerivAt.const_sub 8 (hasDerivAt_id (2 : ℝ))) (HasDerivAt.const_sub 4 (hasDerivAt_id (2 : ℝ)))
  constructor
  · convert h.2.1 using 1 <;> norm_num [temperatureSlice, G, z]
  · convert h.2.2.2 using 1 <;> norm_num [temperatureSlice, F, z]

end GHelm
