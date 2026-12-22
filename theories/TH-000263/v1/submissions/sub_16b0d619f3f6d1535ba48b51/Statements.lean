import Proofs

/-!
# Kernel properties of the single-determinant 1-RDM

These are the individual results packaged by
`SDRDM1.firstOrderReducedDensityMatrix_main` in `Theory.lean`.
-/

open scoped BigOperators

namespace SDRDM1

section General

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {X : Type*} {N : ℕ}

/-- Hermiticity of the kernel: `γ(x,y) = star(γ(y,x))`. -/
theorem gamma_hermitian (D : DeterminantData 𝕜 H X N) (x y : X) :
    D.gamma x y = star (D.gamma y x) := by
  unfold DeterminantData.gamma
  rw [star_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [star_mul, star_star]

/-- The diagonal equals the electron density, including the conjugation convention. -/
theorem gamma_diag_eq_density (D : DeterminantData 𝕜 H X N) (x : X) :
    D.gamma x x = ((D.density x : ℝ) : 𝕜) := by
  simp [DeterminantData.gamma, DeterminantData.density, DeterminantData.value,
    RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-- The electron density is pointwise nonnegative. -/
theorem density_nonneg (D : DeterminantData 𝕜 H X N) (x : X) :
    0 ≤ D.density x := by
  simp only [DeterminantData.density]
  exact Finset.sum_nonneg (fun i _ => by positivity)

/-- The diagonal of the kernel is pointwise nonnegative. -/
theorem gamma_diag_nonneg (D : DeterminantData 𝕜 H X N) (x : X) :
    0 ≤ RCLike.re (D.gamma x x) := by
  rw [gamma_diag_eq_density]
  simpa using density_nonneg D x

/-- Positivity of every finite quadratic form of the kernel.  This is the
one-particle statement that `γ₁` is a positive kernel (a Gram matrix). -/
theorem gamma_psd (D : DeterminantData 𝕜 H X N) (m : ℕ)
    (x : Fin m → X) (c : Fin m → 𝕜) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k * D.gamma (x j) (x k)) := by
  rw [gamma_psd_factor D m x c]
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : RCLike.re ((∑ j : Fin m, star (c j) * D.value (x j) i) *
      star (∑ j : Fin m, star (c j) * D.value (x j) i))
      = ‖∑ j : Fin m, star (c j) * D.value (x j) i‖ ^ 2 := by
    rw [RCLike.star_def, RCLike.mul_conj]
    simp
  rw [h]
  positivity

/-- Evaluation of the density operator on a vector. -/
theorem densityOperator_apply (D : DeterminantData 𝕜 H X N) (v : H) :
    D.densityOperator v =
      ∑ i : Fin N, inner 𝕜 (D.orbital i) v • D.orbital i := by
  simp [DeterminantData.densityOperator, InnerProductSpace.rankOne_apply]

/-- The density operator of a single determinant is idempotent. -/
theorem densityOperator_idempotent (D : DeterminantData 𝕜 H X N) :
    D.densityOperator * D.densityOperator = D.densityOperator := by
  ext v
  simp only [mul_apply_eq_comp, DeterminantData.densityOperator, sum_apply,
    InnerProductSpace.rankOne_apply, map_sum, inner_smul_right,
    D.orthonormal]
  simp

/-- Every occupied orbital is an eigenvector of the density operator with
eigenvalue one. -/
theorem densityOperator_orbital (D : DeterminantData 𝕜 H X N) (i : Fin N) :
    D.densityOperator (D.orbital i) = D.orbital i := by
  rw [densityOperator_apply]
  simp [D.orthonormal]

/-- A vector orthogonal to all occupied orbitals is annihilated by the density
operator, expressing that only occupied orbitals contribute. -/
theorem densityOperator_eq_zero_of_orthogonal (D : DeterminantData 𝕜 H X N)
    (v : H) (h : ∀ i : Fin N, inner 𝕜 (D.orbital i) v = 0) :
    D.densityOperator v = 0 := by
  rw [densityOperator_apply]
  simp [h]

end General

section RealCase

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} {N : ℕ}

/-- Real-orbital specialization: the `star` disappears. -/
theorem gamma_real (D : DeterminantData ℝ H X N) (x y : X) :
    D.gamma x y = ∑ i : Fin N, D.value y i * D.value x i := by
  simp [DeterminantData.gamma]

end RealCase

section ComplexCase

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X : Type*} {N : ℕ}

/-- Complex-orbital specialization: `star` is complex conjugation. -/
theorem gamma_complex (D : DeterminantData ℂ H X N) (x y : X) :
    D.gamma x y = ∑ i : Fin N, star (D.value y i) * D.value x i := rfl

end ComplexCase

section Spin

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {N : ℕ}

/-- Spin summation of the kernel preserves Hermiticity. -/
theorem spinSummedGamma_hermitian {S Γ : Type*} [Fintype Γ]
    (D : DeterminantData 𝕜 H (S × Γ) N) (s s' : S) :
    D.spinSummedGamma s s' = star (D.spinSummedGamma s' s) := by
  unfold DeterminantData.spinSummedGamma
  rw [star_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact gamma_hermitian D (s, σ) (s', σ)

/-- The diagonal of the spin-summed kernel is the sum of the spin-resolved
diagonal densities. -/
theorem spinSummedGamma_diag_eq_density {S Γ : Type*} [Fintype Γ]
    (D : DeterminantData 𝕜 H (S × Γ) N) (s : S) :
    D.spinSummedGamma s s =
      ∑ σ : Γ, ((D.density (s, σ) : ℝ) : 𝕜) := by
  simp [DeterminantData.spinSummedGamma, gamma_diag_eq_density]

end Spin

section Witness

/-- A one-orbital, one-coordinate complex determinant witness. -/
noncomputable def unitDeterminantComplex : DeterminantData ℂ ℂ Unit 1 where
  orbital := fun _ => 1
  eval := fun _ => LinearMap.id
  orthonormal := by
    intro i j
    rw [Subsingleton.elim i j]
    simp

/-- Non-vacuity witness: the kernel and the diagonal density are both `1` for
the one-orbital complex determinant. -/
theorem nontrivial_witness :
    ∃ D : DeterminantData ℂ ℂ Unit 1,
      D.gamma () () = 1 ∧ D.density () = 1 := by
  refine ⟨unitDeterminantComplex, ?_, ?_⟩
  · simp [unitDeterminantComplex, DeterminantData.gamma, DeterminantData.value]
  · simp [unitDeterminantComplex, DeterminantData.density, DeterminantData.value]

/-- Strict positivity witness for the quadratic form `gamma_psd`. -/
theorem nontrivial_psd :
    ∃ (D : DeterminantData ℂ ℂ Unit 1) (c : Fin 1 → ℂ),
      0 < RCLike.re (∑ j : Fin 1, ∑ k : Fin 1,
        star (c j) * c k * D.gamma () ()) := by
  refine ⟨unitDeterminantComplex, fun _ => 1, ?_⟩
  simp [unitDeterminantComplex, DeterminantData.gamma, DeterminantData.value]

end Witness

end SDRDM1
