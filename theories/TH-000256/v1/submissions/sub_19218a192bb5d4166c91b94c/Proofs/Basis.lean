import Definitions

/-!
# Nonorthogonal finite-basis contractions

The main algebraic result identifies the canonical-dual and inverse-overlap
contractions for an arbitrary complex Hermitian overlap matrix.  Completeness is
not a hypothesis.  The inverse-overlap matrix is Hermitian whenever the overlap
is, by `Matrix.conjTranspose_nonsing_inv`.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace RDM1

variable {R : Type*}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The overlap matrix is Hermitian, including for a nonorthogonal basis. -/
theorem overlapMatrix_hermitian [MeasurableSpace R] (μ : Measure R) (χ : ι → R → ℂ) :
    (overlapMatrix μ χ)ᴴ = overlapMatrix μ χ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, overlapMatrix]
  change conj (∫ r, conj (χ b r) * χ a r ∂μ) = _
  rw [← integral_conj]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  simp [mul_comm]

/-- The inverse of a Hermitian matrix is Hermitian. -/
theorem inverse_hermitian_of_hermitian {S : Matrix ι ι ℂ} (hS : Sᴴ = S) :
    (S⁻¹)ᴴ = S⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, hS]

omit [DecidableEq ι] in
/-- Reindex a fourfold finite sum from `(a,b,c,d)` to `(c,d,a,b)`. -/
theorem sum4_swap (f : ι → ι → ι → ι → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
        ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm

/-- Expand the canonical-dual contraction into a fourfold sum. -/
theorem dualContraction_expand (S D : Matrix ι ι ℂ) (χ : ι → R → ℂ) (r r' : R) :
    dualContraction D (canonicalDual S χ) r r' =
      ∑ ρ, ∑ σ, ∑ μ, ∑ ν,
        χ ρ r * S⁻¹ ρ μ * D μ ν * conj (S⁻¹ σ ν) * conj (χ σ r') := by
  unfold dualContraction canonicalDual
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- Canonical-dual contraction equals the primal inverse-overlap contraction.
Only Hermitian overlap is used; orthogonality and completeness are not assumed. -/
theorem dualContraction_eq_inverseContraction {S : Matrix ι ι ℂ} (hS : Sᴴ = S)
    (D : Matrix ι ι ℂ) (χ : ι → R → ℂ) (r r' : R) :
    dualContraction D (canonicalDual S χ) r r' = inverseContraction S D χ r r' := by
  have hSinv : (S⁻¹)ᴴ = S⁻¹ := inverse_hermitian_of_hermitian hS
  have hentry : ∀ σ ν : ι, conj (S⁻¹ σ ν) = S⁻¹ ν σ := by
    intro σ ν
    have h := congr_fun (congr_fun hSinv ν) σ
    exact h
  rw [dualContraction_expand]
  simp_rw [hentry]
  unfold inverseContraction
  simp_rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- In an orthonormal basis the canonical dual is the original basis. -/
theorem canonicalDual_one (χ : ι → R → ℂ) : canonicalDual (1 : Matrix ι ι ℂ) χ = χ := by
  funext μ r
  simp [canonicalDual, Matrix.one_apply]

/-- The inverse-overlap contraction at `S = 1` is the primal contraction. -/
theorem inverseContraction_one (D : Matrix ι ι ℂ) (χ : ι → R → ℂ) (r r' : R) :
    inverseContraction (1 : Matrix ι ι ℂ) D χ r r' = primalContraction D χ r r' := by
  simp [inverseContraction, primalContraction, mul_comm]

/-- Orthonormal specialization of the dual-basis contraction. -/
theorem dualContraction_one (D : Matrix ι ι ℂ) (χ : ι → R → ℂ) (r r' : R) :
    dualContraction D (canonicalDual (1 : Matrix ι ι ℂ) χ) r r' =
      primalContraction D χ r r' := by
  rw [canonicalDual_one]
  rfl

end RDM1
