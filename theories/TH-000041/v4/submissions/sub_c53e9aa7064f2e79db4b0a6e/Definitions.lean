import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RehmWeller
open ChemLean.Kernel

noncomputable def freeEnergy (e eps0 epsS ox red excitation distance : ℝ) :
    Quantity Dimension.energy :=
  ⟨e * (ox - red) - excitation - e ^ 2 / (4 * Real.pi * eps0 * epsS * distance)⟩

end RehmWeller
