import Definitions
import Mathlib.Tactic.Ring

/-!
# Algebraic proofs for Onsager reciprocity and dissipation
-/

namespace ONREC

open ChemLean.Kernel

/-- The two card-level expressions for entropy production agree. -/
theorem entropyProduction_eq_quadraticForm {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    entropyProduction L X = quadraticForm L X := by
  simp [entropyProduction, quadraticForm, phenomenologicalFlux, Matrix.mulVec,
    dotProduct, mul_comm]

/-- Transposing a real matrix does not change its diagonal quadratic form. -/
theorem quadraticForm_transpose {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    quadraticForm L.transpose X = quadraticForm L X := by
  exact Matrix.dotProduct_transpose_mulVec L X X

/-- The symmetric part is symmetric, independently of reciprocity. -/
theorem symmetricPart_isSymm {ι : Type*} (L : Matrix ι ι ℝ) :
    (symmetricPart L).IsSymm := by
  exact (Matrix.isSymm_add_transpose_self L).smul _

/-- Over the reals, the symmetric part is Hermitian. -/
theorem symmetricPart_isHermitian {ι : Type*} (L : Matrix ι ι ℝ) :
    (symmetricPart L).IsHermitian := by
  exact Matrix.isHermitian_iff_isSymm.mpr (symmetricPart_isSymm L)

/-- Only the symmetric part contributes to a real quadratic form. -/
theorem quadraticForm_symmetricPart {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    quadraticForm (symmetricPart L) X = quadraticForm L X := by
  simp only [quadraticForm, symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [Matrix.dotProduct_transpose_mulVec]
  ring

/-- The second law on all real force vectors implies positive semidefiniteness
of the symmetric part.  No symmetry hypothesis on `L` is used. -/
theorem symmetricPart_posSemidef_of_entropyProduction_nonneg {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (hσ : ∀ X, 0 ≤ entropyProduction L X) :
    (symmetricPart L).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symmetricPart_isHermitian L)
  intro X
  have h := hσ X
  rw [entropyProduction_eq_quadraticForm, ← quadraticForm_symmetricPart] at h
  rw [star_trivial]
  exact h

/-- Positive semidefiniteness of the symmetric part gives nonnegative entropy production. -/
theorem entropyProduction_nonneg_of_symmetricPart_posSemidef {ι : Type*} [Fintype ι]
    {L : Matrix ι ι ℝ} (hL : (symmetricPart L).PosSemidef) (X : ForceVector ι) :
    0 ≤ entropyProduction L X := by
  rw [entropyProduction_eq_quadraticForm, ← quadraticForm_symmetricPart]
  have h := hL.dotProduct_mulVec_nonneg X
  rw [star_trivial] at h
  exact h

/-- Dissipation is exactly positive semidefiniteness of the symmetric part. -/
theorem entropyProduction_nonneg_iff_symmetricPart_posSemidef {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) :
    (∀ X, 0 ≤ entropyProduction L X) ↔ (symmetricPart L).PosSemidef :=
  ⟨symmetricPart_posSemidef_of_entropyProduction_nonneg L,
    fun h X => entropyProduction_nonneg_of_symmetricPart_posSemidef h X⟩

/-- Every paired coefficient-times-two-forces term has entropy-production dimension. -/
theorem DimensionalPairing.coefficient_paired_dimension {ι : Type*}
    (D : DimensionalPairing ι) (i j : ι) :
    D.coefficientDimension i j + D.forceDimension j + D.forceDimension i =
      entropyProductionDimension := by
  rw [D.fluxForce, D.entropyPair]

/-- Machine-checked expansion of `J K⁻¹ s⁻¹` into SI base exponents. -/
theorem entropyProductionDimension_eq :
    entropyProductionDimension = { L := 2, M := 1, T := -3, Θ := -1 } := by
  ext <;> rfl

end ONREC
