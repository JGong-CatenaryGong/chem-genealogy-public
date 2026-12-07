import Definitions

namespace SD

variable {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X)

theorem expansion : wave χ x = ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) *
    ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ j, χ j (x (σ j)) := by
  simp [wave, Matrix.det_apply, Units.smul_def, orbitalMatrix]

theorem permute (σ : Equiv.Perm (Fin N)) :
    wave χ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * wave χ x := by
  unfold wave
  change _ * ((orbitalMatrix χ x).submatrix σ id).det = _
  rw [Matrix.det_permute, mul_left_comm]

theorem exchange (i j : Fin N) (h : i ≠ j) :
    wave χ (x ∘ Equiv.swap i j) = -wave χ x := by
  simp [permute, Equiv.Perm.sign_swap h]

theorem exclusion (i j : Fin N) (h : i ≠ j) (e : χ i = χ j) : wave χ x = 0 := by
  have hc (k : Fin N) : orbitalMatrix χ x k i = orbitalMatrix χ x k j :=
    congrFun e (x k)
  simp [wave, Matrix.det_zero_of_column_eq h hc]

end SD
