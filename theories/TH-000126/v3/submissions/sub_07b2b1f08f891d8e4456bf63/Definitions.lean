import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace CNT
open ChemLean.Kernel

noncomputable def energy (γ g r : ℝ) : ℝ :=
  4 * Real.pi * r^2 * γ - (4 * Real.pi / 3) * r^3 * g

noncomputable def criticalRadius (γ g : ℝ) : ℝ := 2 * γ / g

noncomputable def barrier (γ g : ℝ) : ℝ := 16 * Real.pi * γ^3 / (3 * g^2)

noncomputable def physicalBarrier (γ g : ℝ) : Quantity Dimension.energy := ⟨barrier γ g⟩

end CNT
