import Proofs.Algebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Matrix

/-!
# Concrete non-vacuity and independence witnesses
-/

namespace ONREC

/-- A reciprocal matrix with nonzero off-diagonal coupling and positive entropy production. -/
def witnessMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- A nonreciprocal matrix whose quadratic form is nevertheless nonnegative. -/
def positiveNonsymmetricMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]

theorem witnessMatrix_isSymm : witnessMatrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem witnessMatrix_entropyProduction_nonneg (X : Fin 2 → ℝ) :
    0 ≤ entropyProduction witnessMatrix X := by
  simp [entropyProduction, phenomenologicalFlux, witnessMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 0 + X 1)]

theorem positiveNonsymmetricMatrix_entropyProduction_nonneg (X : Fin 2 → ℝ) :
    0 ≤ entropyProduction positiveNonsymmetricMatrix X := by
  simp [entropyProduction, phenomenologicalFlux, positiveNonsymmetricMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0 + X 1)]

theorem positiveNonsymmetricMatrix_not_isSymm : ¬ positiveNonsymmetricMatrix.IsSymm := by
  intro h
  have hij := h.apply 0 1
  norm_num [positiveNonsymmetricMatrix] at hij

/-- The concrete counterexample also has a positive-semidefinite symmetric part. -/
theorem positiveNonsymmetricMatrix_symmetricPart_posSemidef :
    (symmetricPart positiveNonsymmetricMatrix).PosSemidef :=
  symmetricPart_posSemidef_of_entropyProduction_nonneg _
    positiveNonsymmetricMatrix_entropyProduction_nonneg

/-- Positivity and positive semidefiniteness do not imply reciprocal symmetry. -/
theorem positivity_alone_does_not_prove_reciprocity :
    (∀ X, 0 ≤ entropyProduction positiveNonsymmetricMatrix X) ∧
      (symmetricPart positiveNonsymmetricMatrix).PosSemidef ∧
      ¬ positiveNonsymmetricMatrix.IsSymm :=
  ⟨positiveNonsymmetricMatrix_entropyProduction_nonneg,
    positiveNonsymmetricMatrix_symmetricPart_posSemidef,
    positiveNonsymmetricMatrix_not_isSymm⟩

/-- A nonzero entropy-production evaluation for the reciprocal witness. -/
theorem witnessMatrix_entropyProduction_at_one_zero :
    entropyProduction witnessMatrix ![1, 0] = 2 := by
  norm_num [entropyProduction, phenomenologicalFlux, witnessMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

end ONREC
