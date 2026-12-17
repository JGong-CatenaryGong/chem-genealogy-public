import Definitions

open scoped BigOperators Matrix.Norms.Frobenius

namespace PIMD

variable {d : ℕ}

/-- Semigroup law for the heat operator. -/
lemma heatOp_mul_heatOp (A : Mat d) (t s : ℝ) :
    heatOp A t * heatOp A s = heatOp A (t + s) := by
  unfold heatOp
  have hsum : (-(t : ℂ)) • A + (-(s : ℂ)) • A = (-((t + s : ℝ)) : ℂ) • A := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [← hsum, Matrix.exp_add_of_commute]
  exact Commute.smul_left (Commute.smul_right (Commute.refl A) (-(s : ℂ))) (-(t : ℂ))

/-- Powers of the heat operator. -/
lemma heatOp_pow (A : Mat d) (t : ℝ) (P : ℕ) :
    (heatOp A t) ^ P = heatOp A ((P : ℝ) * t) := by
  induction P with
  | zero =>
      simp [heatOp]
  | succ P ih =>
      rw [pow_succ, ih, heatOp_mul_heatOp]
      congr 1
      push_cast
      ring

/-- Primitive symmetric Trotter partition function equals the ring-polymer bead sum. -/
theorem ringPartition_eq_ringPolymerPartition (H : SplitHamiltonian d) (β : ℝ) (n : ℕ) :
    ringPartition H β (n + 1) = ringPolymerPartition H β (n + 1) := by
  unfold ringPartition trotterOp ringPolymerPartition beadSum
  exact (bead_sum_succ (primitiveKernel H (β / ((n + 1 : ℕ) : ℝ))) n).symm

/-- Cyclic trace identity `Tr((XYX)^P) = Tr((XXY)^P)` for `P ≠ 0`. -/
lemma trace_pow_cycle (X Y : Mat d) (P : ℕ) (hP : P ≠ 0) :
    ((X * Y * X) ^ P).trace = ((X * X * Y) ^ P).trace := by
  have h := Matrix.trace_mul_pow_comm_of_ne_zero (X * Y) X hP
  simpa [Matrix.mul_assoc] using h

/-- The symmetric splitting can be cyclicized to `(e^{-τT} e^{-τV})^P`. -/
theorem ringPartition_eq_product_trace (H : SplitHamiltonian d) (β : ℝ) (P : ℕ) (hP : P ≠ 0) :
    ringPartition H β P = ((heatOp H.T (β / P) * heatOp H.V (β / P)) ^ P).trace := by
  unfold ringPartition trotterOp primitiveKernel
  rw [trace_pow_cycle (heatOp H.T (β / P / 2)) (heatOp H.V (β / P)) P hP]
  have hA : heatOp H.T (β / P / 2) * heatOp H.T (β / P / 2) = heatOp H.T (β / P) := by
    rw [heatOp_mul_heatOp]
    congr 1
    ring
  rw [hA]

/-- Swapping kinetic and potential terms does not change the symmetric Trotter trace. -/
theorem ringPartition_swap (H : SplitHamiltonian d) (β : ℝ) (P : ℕ) (hP : P ≠ 0) :
    ringPartition ⟨H.V, H.T, H.hV, H.hT⟩ β P = ringPartition H β P := by
  rw [ringPartition_eq_product_trace ⟨H.V, H.T, H.hV, H.hT⟩ β P hP,
      ringPartition_eq_product_trace H β P hP]
  exact (Matrix.trace_mul_pow_comm (heatOp H.T (β / P)) (heatOp H.V (β / P)) P).symm

/-- Exponential of a real diagonal matrix. -/
lemma heatOp_diagonal (w : Fin d → ℝ) (t : ℝ) :
    heatOp (Matrix.diagonal (fun i => (w i : ℂ))) t =
      Matrix.diagonal (fun i => ((Real.exp (-(t * w i)) : ℝ) : ℂ)) := by
  unfold heatOp
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  change Complex.exp ((-(t : ℂ)) • (w i : ℂ)) = ((Real.exp (-(t * w i)) : ℝ) : ℂ)
  have harg : (-(t : ℂ)) • (w i : ℂ) = ((-(t * w i) : ℝ) : ℂ) := by
    rw [Algebra.smul_def]
    simp
  rw [harg, ← Complex.ofReal_exp]

lemma diagonalHamiltonian_T (d : ℕ) (t v : Fin d → ℝ) :
    (diagonalHamiltonian d t v).T = Matrix.diagonal (fun i => (t i : ℂ)) := rfl

lemma diagonalHamiltonian_V (d : ℕ) (t v : Fin d → ℝ) :
    (diagonalHamiltonian d t v).V = Matrix.diagonal (fun i => (v i : ℂ)) := rfl

lemma diagonalHamiltonian_add (d : ℕ) (t v : Fin d → ℝ) :
    (diagonalHamiltonian d t v).T + (diagonalHamiltonian d t v).V =
      Matrix.diagonal (fun i => ((t i + v i : ℝ) : ℂ)) := by
  unfold diagonalHamiltonian
  dsimp
  rw [Matrix.diagonal_add]
  congr 1
  funext i
  rw [← Complex.ofReal_add]

/-- Product of diagonal heat operators is the heat operator of the summed energies. -/
lemma heatOp_diagonal_mul (t v : Fin d → ℝ) (τ : ℝ) :
    heatOp (Matrix.diagonal (fun i => (t i : ℂ))) τ *
      heatOp (Matrix.diagonal (fun i => (v i : ℂ))) τ =
    heatOp (Matrix.diagonal (fun i => ((t i + v i : ℝ) : ℂ))) τ := by
  rw [heatOp_diagonal t τ, heatOp_diagonal v τ, heatOp_diagonal (fun i => t i + v i) τ]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 1
  ring

/-- For commuting diagonal Hamiltonians the Trotter partition function is exact. -/
theorem ringPartition_diagonal_eq_quantum (d : ℕ) (t v : Fin d → ℝ) (β : ℝ) (P : ℕ)
    (hP : 0 < P) :
    ringPartition (diagonalHamiltonian d t v) β P =
      quantumPartition (diagonalHamiltonian d t v) β := by
  have hPne : P ≠ 0 := Nat.ne_of_gt hP
  rw [ringPartition_eq_product_trace (diagonalHamiltonian d t v) β P hPne]
  unfold quantumPartition
  have hsum : Matrix.diagonal (fun i => (t i : ℂ)) + Matrix.diagonal (fun i => (v i : ℂ)) =
      Matrix.diagonal (fun i => ((t i + v i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [← Complex.ofReal_add]
  have hprod : heatOp (Matrix.diagonal (fun i => (t i : ℂ))) (β / P) *
      heatOp (Matrix.diagonal (fun i => (v i : ℂ))) (β / P) =
      heatOp (Matrix.diagonal (fun i => ((t i + v i : ℝ) : ℂ))) (β / P) :=
    heatOp_diagonal_mul t v (β / P)
  change ((heatOp (Matrix.diagonal (fun i => (t i : ℂ))) (β / P) *
      heatOp (Matrix.diagonal (fun i => (v i : ℂ))) (β / P)) ^ P).trace =
    Matrix.trace (heatOp (Matrix.diagonal (fun i => (t i : ℂ)) +
      Matrix.diagonal (fun i => (v i : ℂ))) β)
  rw [hsum, hprod, heatOp_pow]
  congr 1
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
  field_simp

end PIMD
