import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace LDAX

abbrev Space := Fin 3 → ℝ

noncomputable def localEnergy (f : ℝ → ℝ) (ρ : Space → ℝ) : ℝ :=
  ∫ x, f (ρ x)

noncomputable def dirac (s : ℝ) : ℝ :=
  -(3/4 : ℝ) * (3/Real.pi)^(1/3 : ℝ) * s^(4/3 : ℝ)

noncomputable def potential (s : ℝ) : ℝ :=
  -(3/Real.pi)^(1/3 : ℝ) * s^(1/3 : ℝ)

def xcDensity (ε : ℝ → ℝ) (s : ℝ) : ℝ := s * ε s

noncomputable def spinDensity (a b : ℝ) : ℝ :=
  -(3/4 : ℝ) * (6/Real.pi)^(1/3 : ℝ) * (a^(4/3 : ℝ) + b^(4/3 : ℝ))

noncomputable def spinEnergy (a b : Space → ℝ) : ℝ :=
  ∫ x, spinDensity (a x) (b x)

def typedEnergy (hartrees : ℝ) : ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy :=
  ⟨hartrees⟩

end LDAX
