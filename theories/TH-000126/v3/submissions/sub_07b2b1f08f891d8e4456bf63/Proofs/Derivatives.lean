import Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

namespace CNT

theorem slope (γ g r : ℝ) :
    deriv (energy γ g) r = 4 * Real.pi * r * (2 * γ - g * r) := by
  have hsurf := ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi)).mul_const γ
  have hbulk := ((hasDerivAt_pow 3 r).const_mul (4 * Real.pi / 3)).mul_const g
  unfold energy
  refine (hsurf.sub hbulk).deriv.trans ?_
  ring

theorem curvature (γ g r : ℝ) :
    deriv (deriv (energy γ g)) r = 8 * Real.pi * (γ - g * r) := by
  rw [show deriv (energy γ g) = (fun x => 4 * Real.pi * x * (2 * γ - g * x)) from
    funext (slope γ g)]
  have hleft := (hasDerivAt_id' r).const_mul (4 * Real.pi)
  have hright := (hasDerivAt_const r (2 * γ)).sub ((hasDerivAt_id' r).const_mul g)
  refine (hleft.mul hright).deriv.trans ?_
  simp only [Pi.sub_apply]
  ring

end CNT
