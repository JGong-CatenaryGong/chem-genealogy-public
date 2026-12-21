import Definitions

/-!
# Diagonal and normalization of the first-order reduced density matrix

`gamma1_diagonal` identifies the complex diagonal kernel with the real electron
density.  `integral_electronDensity` proves the electron-number normalization
from the wavefunction's explicit normalization field; no antisymmetry premise is
used by this marginal-integration argument.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM1

variable {R : Type*} [MeasurableSpace R]
variable {μ : Measure R} {n : ℕ} {Ψ : R → (Fin n → R) → ℂ}

/-- The diagonal of `gamma1` is the real electron density, coerced to `ℂ`. -/
theorem gamma1_diagonal (r : R) :
    gamma1 μ n Ψ r r = (electronDensity μ n Ψ r : ℂ) := by
  unfold gamma1 electronDensity
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  calc
    ∫ z, conj (Ψ r z) * Ψ r z ∂tailMeasure μ n =
        ∫ z, (↑(‖Ψ r z‖ ^ 2) : ℂ) ∂tailMeasure μ n := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simpa using Complex.conj_mul' (Ψ r z)
    _ = ((∫ z, ‖Ψ r z‖ ^ 2 ∂tailMeasure μ n : ℝ) : ℂ) := integral_ofReal

/-- The diagonal electron density is pointwise nonnegative. -/
theorem electronDensity_nonneg (r : R) : 0 ≤ electronDensity μ n Ψ r := by
  unfold electronDensity
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- A normalized wavefunction has electron density integrating to `n + 1`. -/
theorem integral_electronDensity (W : ElectronWavefunction μ n) :
    ∫ r, electronDensity μ n W.amplitude r ∂μ = (n + 1 : ℕ) := by
  unfold electronDensity
  rw [integral_const_mul, W.normalized, mul_one]

/-- Complex diagonal-kernel form of electron-number normalization. -/
theorem integral_gamma1_diagonal (W : ElectronWavefunction μ n) :
    ∫ r, gamma1 μ n W.amplitude r r ∂μ = ((n + 1 : ℕ) : ℂ) := by
  calc
    ∫ r, gamma1 μ n W.amplitude r r ∂μ =
        ∫ r, (electronDensity μ n W.amplitude r : ℂ) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro r
      exact gamma1_diagonal r
    _ = ((∫ r, electronDensity μ n W.amplitude r ∂μ : ℝ) : ℂ) := integral_ofReal
    _ = ((n + 1 : ℕ) : ℂ) := by rw [integral_electronDensity W]; simp

end RDM1
