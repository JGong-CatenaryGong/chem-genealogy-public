import Proofs

/-!
# Card-level statements for TH-000259

`pairDensity_integral_eq` is the primary card-level theorem: for a normalized,
measurable, antisymmetric `N = n + 2` electron wavefunction, the double spatial integral
of the electron pair density is `N(N-1) = orderedPairCount (n+2)`.

The theorem `pairDensityE_integral_eq` (in `Proofs/Measure.lean`) is the corresponding
statement for extended nonnegative integrals, and `twoRDM_diag_eq_pairDensity` identifies
the pair density with the diagonal of the second-order reduced density matrix.
-/

noncomputable section

open MeasureTheory

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- Card-level normalization theorem: the double spatial integral of the electron pair
density equals the number of ordered electron pairs `N(N-1)`. -/
theorem pairDensity_integral_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_main μ n Ψ hAnti hMeas hNorm

end PDEN2
