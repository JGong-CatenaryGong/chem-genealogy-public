import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Avrami
open ChemLean.Kernel

noncomputable def fraction (k n t : ℝ) : ℝ := 1 - Real.exp (-(k * t ^ n))

noncomputable def halfTime (k n : ℝ) : ℝ := (Real.log 2 / k) ^ (1 / n)

noncomputable def physicalHalfTime (u : SIUnit Dimension.time) (k n : ℝ) :
    Quantity Dimension.time := u.ofValue (halfTime k n)

theorem halfTime_in_unit (u : SIUnit Dimension.time) (k n : ℝ) :
    u.valueIn (physicalHalfTime u k n) = halfTime k n :=
  u.valueIn_ofValue _

end Avrami
