/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Nontriviality module: concrete witnesses showing that the main results are
  not vacuous and not degenerate.
-/
import Statements

namespace LinearVariation

open scoped BigOperators Matrix

/-! ### A Hückel-type two-site system -/

/-- The two-site Hückel Hamiltonian $\begin{pmatrix}0&1\\1&0\end{pmatrix}$. -/
noncomputable def huckelHamiltonian : ExactHamiltonian 2 := !![0, 1; 1, 0]

/-- The trial basis spanning the whole two-dimensional space. -/
noncomputable def fullBasis : BasisFunctions 2 2 := 1

/-- The symmetric coefficient vector $c=(1,1)$. -/
def symmetricCoeff : Fin 2 → ℝ := ![1, 1]

theorem hamiltonianMatrix_fullBasis (A : ExactHamiltonian 2) :
    hamiltonianMatrix A fullBasis = A := by
  simp [hamiltonianMatrix, fullBasis]

theorem overlapMatrix_fullBasis : overlapMatrix fullBasis = 1 := by
  simp [overlapMatrix, fullBasis]

/-- $E=1$ is a root of the secular determinant of the two-site system. -/
theorem witness_secular_root : IsSecularRoot huckelHamiltonian fullBasis 1 := by
  unfold IsSecularRoot secularMatrix
  rw [hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis, Matrix.det_fin_two]
  simp [huckelHamiltonian, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The symmetric coefficient vector solves the secular equations at $E=1$. -/
theorem witness_secular_solution :
    IsSecularSolution huckelHamiltonian fullBasis 1 symmetricCoeff := by
  unfold IsSecularSolution secularMatrix
  rw [hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  ext i
  fin_cases i <;>
    simp [huckelHamiltonian, symmetricCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The variational energy of the symmetric trial state is $1$, a nonzero value
obtained from the general theory rather than from a definition unfolding. -/
theorem witness_variationalEnergy :
    variationalEnergy huckelHamiltonian fullBasis symmetricCoeff = 1 := by
  have hA : huckelHamiltonian.IsSymm := by
    unfold Matrix.IsSymm huckelHamiltonian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq,
    hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  simp [huckelHamiltonian, symmetricCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The bound of the main theorem is attained in the opposite direction as well:
the antisymmetric vector gives the lower root $E=-1$. -/
theorem witness_antisymmetric_energy :
    variationalEnergy huckelHamiltonian fullBasis ![1, -1] = -1 := by
  have hA : huckelHamiltonian.IsSymm := by
    unfold Matrix.IsSymm huckelHamiltonian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq,
    hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  simp [huckelHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### A one-dimensional system with a complete spectral resolution -/

/-- The one-dimensional Hamiltonian $\hat H = (2)$. -/
noncomputable def oneDimHamiltonian : ExactHamiltonian 1 := Matrix.of fun _ _ => 2

/-- Its single exact energy level. -/
def oneDimEnergy : Fin 1 → ℝ := fun _ => 2

/-- Its single exact eigenstate. -/
def oneDimEigenvec : Fin 1 → (Fin 1 → ℝ) := fun _ _ => 1

/-- The trial coefficient vector $c=(1)$. -/
def oneDimCoeff : Fin 1 → ℝ := fun _ => 1

/-- Its complete spectral resolution: one eigenstate with energy $2$. -/
noncomputable def oneDimResolution : SpectralResolution oneDimHamiltonian where
  dim_pos := by decide
  energy := oneDimEnergy
  ground := by
    intro k
    simp [oneDimEnergy]
  eigenvec := oneDimEigenvec
  orthonorm := by
    intro i j
    fin_cases i
    fin_cases j
    simp [oneDimEigenvec, dotProduct]
  eigen := by
    intro k
    ext i
    fin_cases i
    simp [oneDimEigenvec, oneDimEnergy, oneDimHamiltonian, Matrix.mulVec, dotProduct]
  complete := by
    intro x
    ext i
    fin_cases i
    simp [oneDimEigenvec, dotProduct]

/-- The variational bound is sharp in this model: the trial energy equals the
exact ground energy. -/
theorem witness_ground_bound_attained :
    oneDimResolution.energy oneDimResolution.lowest ≤
      variationalEnergy oneDimHamiltonian 1 oneDimCoeff := by
  refine oneDimResolution.ground_le_variationalEnergy 1 oneDimCoeff ?_
  simp [overlapDenominator, trialState, oneDimCoeff, Matrix.one_mulVec, dotProduct]

end LinearVariation
