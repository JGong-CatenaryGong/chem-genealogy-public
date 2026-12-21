import Proofs.Wavefunction
import Proofs.Basis

/-! # Bundled first-order reduced density matrix result -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace RDM1

/-- Combined real-space and finite-basis statement of the Theory Card. -/
theorem rdm1_main {R : Type*} [MeasurableSpace R] {μ : Measure R} {n : ℕ}
    (W : ElectronWavefunction μ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : Sᴴ = S) (D : Matrix ι ι ℂ) (χ : ι → R → ℂ)
    (r r' : R) :
    gamma1 μ n W.amplitude r r = (electronDensity μ n W.amplitude r : ℂ) ∧
      0 ≤ electronDensity μ n W.amplitude r ∧
      (∫ x, electronDensity μ n W.amplitude x ∂μ) = (n + 1 : ℕ) ∧
      dualContraction D (canonicalDual S χ) r r' = inverseContraction S D χ r r' ∧
      inverseContraction (1 : Matrix ι ι ℂ) D χ r r' = primalContraction D χ r r' ∧
      dualContraction D (canonicalDual (1 : Matrix ι ι ℂ) χ) r r' =
        primalContraction D χ r r' := by
  exact ⟨gamma1_diagonal r, electronDensity_nonneg r, integral_electronDensity W,
    dualContraction_eq_inverseContraction hS D χ r r',
    inverseContraction_one D χ r r', dualContraction_one D χ r r'⟩

end RDM1
