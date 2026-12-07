import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MarkHouwink

noncomputable def viscosity (K a m : ℝ) : ℝ := K * m ^ a

noncomputable def logResponse (K a : ℝ) : ChemLean.Kernel.AffineResponse where
  slope := a
  intercept := Real.log K
  convention := ⟨"ln [η]", "1", "fixed mass and intrinsic viscosity units"⟩

end MarkHouwink
