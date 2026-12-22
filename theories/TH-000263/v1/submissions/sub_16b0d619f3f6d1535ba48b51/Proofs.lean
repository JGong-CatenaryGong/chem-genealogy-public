import Definitions

/-!
# Algebraic factorization underlying positivity

For points `x j` and coefficients `c j`, the quadratic form of the kernel
`γ₁` factors as `∑ᵢ Aᵢ (star Aᵢ)` with `Aᵢ = ∑ⱼ star(c j) φᵢ(x j)`.
This finite-sum reindexing is the substantive step behind `gamma_psd`; it is
not an unfolding of a definition.
-/

open scoped BigOperators

namespace SDRDM1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {X : Type*} {N : ℕ}

/-- Factorization of the quadratic form of `gamma` into a sum of norm squares. -/
theorem gamma_psd_factor (D : DeterminantData 𝕜 H X N) (m : ℕ)
    (x : Fin m → X) (c : Fin m → 𝕜) :
    (∑ j : Fin m, ∑ k : Fin m, star (c j) * c k * D.gamma (x j) (x k))
      = ∑ i : Fin N, (∑ j : Fin m, star (c j) * D.value (x j) i) *
          star (∑ j : Fin m, star (c j) * D.value (x j) i) := by
  let f : Fin m → Fin m → Fin N → 𝕜 := fun j k i =>
    star (c j) * c k * (star (D.value (x k) i) * D.value (x j) i)
  have h1 : (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k * D.gamma (x j) (x k))
      = ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin N, f j k i := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [DeterminantData.gamma, Finset.mul_sum]
  have h2 : (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin N, f j k i)
      = ∑ i : Fin N, ∑ k : Fin m, ∑ j : Fin m, f j k i := by
    calc
      (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin N, f j k i)
          = ∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin N, f j k i := by
            rw [Finset.sum_comm]
      _ = ∑ k : Fin m, ∑ i : Fin N, ∑ j : Fin m, f j k i := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ i : Fin N, ∑ k : Fin m, ∑ j : Fin m, f j k i := by
            rw [Finset.sum_comm]
  have h3 : ∀ i : Fin N,
      (∑ k : Fin m, ∑ j : Fin m, f j k i)
      = (∑ j : Fin m, star (c j) * D.value (x j) i) *
        star (∑ j : Fin m, star (c j) * D.value (x j) i) := by
    intro i
    set A : 𝕜 := ∑ j : Fin m, star (c j) * D.value (x j) i
    have hA : star (∑ j : Fin m, star (c j) * D.value (x j) i)
        = ∑ k : Fin m, c k * star (D.value (x k) i) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_star]
      ring
    rw [hA]
    change (∑ k : Fin m, ∑ j : Fin m,
      (star (c j) * c k) * (star (D.value (x k) i) * D.value (x j) i))
      = A * (∑ k : Fin m, c k * star (D.value (x k) i))
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ => h3 i

end SDRDM1
