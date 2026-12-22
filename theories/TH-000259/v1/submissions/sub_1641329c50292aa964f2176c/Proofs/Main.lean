import Proofs.Basic
import Proofs.Measure

/-!
# Main normalization theorem and unique-pair form (TH-000259)

`pairDensity_integral_eq_main` is the normalization theorem with the card's antisymmetry
hypothesis present.  `pairDensity_integral_eq_two_mul_uniquePairCount` specializes the
right-hand side to twice the number of unique electron pairs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- For a normalized, measurable, antisymmetric `N = n + 2` electron wavefunction, the
double spatial integral of the pair density equals `N(N-1)`. -/
theorem pairDensity_integral_eq_main (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_of_normalized μ n Ψ hMeas hNorm

/-- The double integral of the pair density equals twice the number of unique electron
pairs, i.e. twice `N(N-1)/2`. -/
theorem pairDensity_integral_eq_two_mul_uniquePairCount
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = 2 * (uniquePairCount (n + 2) : ℝ) := by
  rw [pairDensity_integral_eq_main μ n Ψ hAnti hMeas hNorm]
  exact_mod_cast (uniquePairCount_two_mul (n + 2)).symm

end PDEN2

namespace PDEN2

/-- The spin-suppressed three-dimensional specialization with `X = ℝ × ℝ × ℝ` and
Lebesgue measure.  This is the card's spatial setting; lengths are in bohr in the atomic-unit
convention. -/
theorem pairDensity_integral_eq_spatial3D (n : ℕ)
    (Ψ : (Fin (n + 2) → (ℝ × ℝ × ℝ)) → ℂ)
    (hAnti : IsAntisymmetric Ψ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized (volume : Measure (ℝ × ℝ × ℝ)) Ψ) :
    ∫ r1, ∫ r2, pairDensity (volume : Measure (ℝ × ℝ × ℝ)) n Ψ r1 r2
        ∂(volume : Measure (ℝ × ℝ × ℝ)) ∂(volume : Measure (ℝ × ℝ × ℝ))
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_of_normalized (volume : Measure (ℝ × ℝ × ℝ)) n Ψ hMeas hNorm

end PDEN2
