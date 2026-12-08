import ChemLean.Kernel.Spectral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FGR
open MeasureTheory

def selectedEnergy (Ei ℏ ω : ℝ) : ℝ := Ei + ℏ * ω

noncomputable def transition (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (φ : ℝ → ℝ) : ℝ :=
  (2 * Real.pi / ℏ) * ∫ E, ‖V E‖^2 * φ E ∂Measure.dirac (selectedEnergy Ei ℏ ω)

noncomputable def totalRate (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (ρ : ℝ → ℝ) : ℝ :=
  transition Ei ℏ ω V ρ

theorem transition_eval (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (φ : ℝ → ℝ) :
    transition Ei ℏ ω V φ =
      (2 * Real.pi / ℏ) * ‖V (selectedEnergy Ei ℏ ω)‖^2 * φ (selectedEnergy Ei ℏ ω) := by
  rw [transition, integral_dirac, mul_assoc]

end FGR
