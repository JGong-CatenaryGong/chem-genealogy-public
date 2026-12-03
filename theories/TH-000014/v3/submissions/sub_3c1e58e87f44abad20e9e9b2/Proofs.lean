import Statements
import Mathlib.Tactic.NormNum

namespace BIND

open ChemLean.Kernel

theorem equilibrium_occupancy_numeric :
    (2 : ℝ) / 3 = fractionalOccupancy 1 2 := by
  let rates : PreEquilibriumApprox := {
    kForward := 2
    kForward_pos := by norm_num
    kReverse := 2
    kReverse_pos := by norm_num
  }
  have h := equilibrium_occupancy rates 2 3 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [rates])
  simpa [rates, dissociationConstant, fractionalOccupancy] using h

end BIND
