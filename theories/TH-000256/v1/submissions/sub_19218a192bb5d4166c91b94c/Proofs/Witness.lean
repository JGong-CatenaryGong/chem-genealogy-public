import Proofs.Main
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete non-vacuity and nonorthogonality witnesses

A one-electron Dirac-measure wavefunction checks the normalization result.  A
one-dimensional complex matrix example with overlap `2` and coefficient `4`
checks the inverse-overlap contraction away from the orthonormal case.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace RDM1

/-- Normalized one-electron amplitude on a singleton measure space. -/
def unitAmplitude : Unit → (Fin 0 → Unit) → ℂ := fun _ _ => 1

/-- The singleton one-electron wavefunction is normalized and antisymmetric. -/
def unitWavefunction : ElectronWavefunction (Measure.dirac ()) 0 where
  amplitude := unitAmplitude
  normalized := by simp [tailMeasure, unitAmplitude]
  antisymmetric := by
    intro i j hij
    fin_cases i
    fin_cases j
    exact (hij rfl).elim

/-- Exact nonzero diagonal density of the one-electron witness. -/
theorem unit_electronDensity : electronDensity (Measure.dirac ()) 0 unitAmplitude () = 1 := by
  simp [electronDensity, tailMeasure, unitAmplitude]

/-- Non-vacuity check for the marginal normalization theorem. -/
theorem unit_normalization_witness :
    electronDensity (Measure.dirac ()) 0 unitAmplitude () = 1 ∧
      (∫ r, electronDensity (Measure.dirac ()) 0 unitWavefunction.amplitude r
        ∂Measure.dirac ()) = 1 := by
  refine ⟨unit_electronDensity, ?_⟩
  rw [show unitWavefunction.amplitude = unitAmplitude from rfl]
  exact integral_electronDensity unitWavefunction

/-- A `1 × 1` complex matrix with every entry equal to `s`. -/
def scalarMatrix (s : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => s

/-- The singleton primal basis used in the nonorthogonal witness. -/
def unitBasis : Fin 1 → Unit → ℂ := fun _ _ => 1

/-- Inverse of a nonsingular `1 × 1` scalar matrix. -/
theorem scalarMatrix_inv {s : ℂ} (hs : s ≠ 0) :
    (scalarMatrix s)⁻¹ = scalarMatrix s⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix, Matrix.mul_apply, hs]

/-- A scalar matrix whose entry is fixed by conjugation is Hermitian. -/
theorem scalarMatrix_hermitian (s : ℂ) (hs : conj s = s) :
    (scalarMatrix s)ᴴ = scalarMatrix s := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix, hs]

/-- A genuinely nonorthogonal one-dimensional overlap and coefficient matrix give
`S⁻¹ D S⁻¹ = 1`; both contractions evaluate to the same nonzero kernel value. -/
theorem nonorthonormal_basis_witness :
    scalarMatrix (2 : ℂ) 0 0 = 2 ∧
      dualContraction (scalarMatrix 4) (canonicalDual (scalarMatrix 2) unitBasis) () () = 1 ∧
      inverseContraction (scalarMatrix 2) (scalarMatrix 4) unitBasis () () = 1 := by
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hinv : (scalarMatrix (2 : ℂ))⁻¹ = scalarMatrix (2 : ℂ)⁻¹ := scalarMatrix_inv htwo
  have heq := dualContraction_eq_inverseContraction
    (scalarMatrix_hermitian (2 : ℂ) (by rw [starRingEnd_apply, star_ofNat]))
    (scalarMatrix 4) unitBasis () ()
  refine ⟨rfl, ?_, ?_⟩
  · rw [heq]
    unfold inverseContraction
    rw [hinv]
    simp [scalarMatrix, unitBasis, Matrix.mul_apply]
    norm_num
  · unfold inverseContraction
    rw [hinv]
    simp [scalarMatrix, unitBasis, Matrix.mul_apply]
    norm_num

end RDM1
