import Definitions

open MeasureTheory

namespace LDAX

theorem lda_formula (ρ : Space → ℝ) :
    (typedEnergy (localEnergy dirac ρ)).val =
      -(3/4 : ℝ) * (3/Real.pi)^(1/3 : ℝ) * ∫ x, ρ x ^ (4/3 : ℝ) := by
  exact integral_const_mul _ _

theorem lsda_formula (a b : Space → ℝ) :
    (typedEnergy (spinEnergy a b)).val =
      -(3/4 : ℝ) * (6/Real.pi)^(1/3 : ℝ) * ∫ x, (a x ^ (4/3 : ℝ) + b x ^ (4/3 : ℝ)) := by
  exact integral_const_mul _ _

end LDAX
