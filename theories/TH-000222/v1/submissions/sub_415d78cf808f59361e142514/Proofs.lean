import Statements

open scoped BigOperators Matrix.Norms.Frobenius

namespace PIMD

/-- The exact quantum partition function of a diagonal Hamiltonian equals the classical
discrete-ensemble partition function of its energies. -/
theorem diagonal_quantumPartition_eq_discreteEnsemble (d : ℕ) (t v : Fin (d + 1) → ℝ)
    (β : ℝ) (hβ : 0 < β) :
    quantumPartition (diagonalHamiltonian (d + 1) t v) β =
      ((spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction : ℂ) := by
  unfold quantumPartition
  have hsum : Matrix.diagonal (fun i : Fin (d + 1) => (t i : ℂ)) +
      Matrix.diagonal (fun i : Fin (d + 1) => (v i : ℂ)) =
      Matrix.diagonal (fun i => ((t i + v i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [← Complex.ofReal_add]
  change Matrix.trace (heatOp (Matrix.diagonal (fun i => (t i : ℂ)) +
      Matrix.diagonal (fun i => (v i : ℂ))) β) = _
  rw [hsum, heatOp_diagonal, Matrix.trace_diagonal]
  change (∑ i : Fin (d + 1), ((Real.exp (-(β * (t i + v i))) : ℝ) : ℂ)) = _
  unfold ChemLean.Kernel.DiscreteEnsemble.partitionFunction
  unfold ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight
  dsimp only [spectralEnsemble]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_mul]

/-- Ring-polymer Trotter partition function of a diagonal model is the classical
discrete-ensemble partition function exactly, for every bead number `P > 0`. -/
theorem ringPartition_diagonal_eq_discreteEnsemble (d : ℕ) (t v : Fin (d + 1) → ℝ)
    (β : ℝ) (hβ : 0 < β) (P : ℕ) (hP : 0 < P) :
    ringPartition (diagonalHamiltonian (d + 1) t v) β P =
      ((spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction : ℂ) := by
  rw [ringPartition_diagonal_eq_quantum (d + 1) t v β P hP,
      diagonal_quantumPartition_eq_discreteEnsemble d t v β hβ]

end PIMD
