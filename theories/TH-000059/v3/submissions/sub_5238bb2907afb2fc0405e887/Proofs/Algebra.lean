/-
  Algebraic core for TH-000059.  No measure theory is imported: the integral
  is a declared complex-linear functional, and all work below is finite-sum
  algebra over ℂ plus the explicit convention fields.
-/
import Definitions
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi

namespace CSDM

open scoped BigOperators

/-- $P=P^\dagger$: conjugate symmetry of the density matrix follows from its
definition alone, without any normalisation or overlap assumption. -/
lemma densityMatrix_hermitian {n m : ℕ} (C : Fin n → Fin m → ℂ) :
    IsHermitian (densityMatrix C) := by
  intro μ ν
  simp [densityMatrix, mul_comm]

/-- Reordering lemma: move the occupied-index sum out of the density matrix
and commute the three scalar factors.  This is the only place where finite
sums are permuted. -/
lemma sum_densityMatrix_mul {n m : ℕ} (C : Fin n → Fin m → ℂ)
    (A : Fin n → Fin n → ℂ) :
    (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * A μ ν) =
      2 * ∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
        star (C μ i) * A μ ν * C ν i := by
  simp only [densityMatrix]
  have h1 :
      (∑ μ : Fin n, ∑ ν : Fin n, (2 * ∑ i : Fin m, star (C μ i) * C ν i) * A μ ν) =
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ i : Fin m,
          (2 * (star (C μ i) * C ν i)) * A μ ν := by
    apply Finset.sum_congr rfl
    intro μ hμ
    apply Finset.sum_congr rfl
    intro ν hν
    rw [Finset.mul_sum, Finset.sum_mul]
  have h2 :
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ i : Fin m,
          (2 * (star (C μ i) * C ν i)) * A μ ν) =
        ∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
          (2 * (star (C μ i) * C ν i)) * A μ ν := by
    calc
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ i : Fin m,
          (2 * (star (C μ i) * C ν i)) * A μ ν)
          = ∑ μ : Fin n, ∑ i : Fin m, ∑ ν : Fin n,
              (2 * (star (C μ i) * C ν i)) * A μ ν := by
              apply Finset.sum_congr rfl
              intro μ hμ
              rw [Finset.sum_comm]
      _ = ∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
              (2 * (star (C μ i) * C ν i)) * A μ ν := by
              rw [Finset.sum_comm]
  have h3 :
      (∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
          (2 * (star (C μ i) * C ν i)) * A μ ν) =
        2 * ∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
          star (C μ i) * A μ ν * C ν i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ hμ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    ring
  rw [h1, h2, h3]

/-- Forward index order: $\sum_{\mu\nu}P_{\mu\nu}S_{\mu\nu}=2m$, using only
$c_i^\dagger S c_i=1$. -/
lemma forward_sum_eq_two_mul_occ {n m : ℕ} (C : Fin n → Fin m → ℂ)
    (S : Fin n → Fin n → ℂ) (hn : OrbitalsNormalized C S) :
    (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S μ ν) = (2 * m : ℂ) := by
  have hn' : ∀ i : Fin m,
      (∑ μ : Fin n, ∑ ν : Fin n, star (C μ i) * S μ ν * C ν i) = 1 := by
    simpa [OrbitalsNormalized] using hn
  rw [sum_densityMatrix_mul C S]
  have hsum : (∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
      star (C μ i) * S μ ν * C ν i) = (m : ℂ) := by
    calc
      (∑ i : Fin m, ∑ μ : Fin n, ∑ ν : Fin n,
          star (C μ i) * S μ ν * C ν i)
          = ∑ i : Fin m, (1 : ℂ) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hn' i
      _ = (m : ℂ) := by simp
  rw [hsum]

/-- Linearity of the declared integral turns the density definition into the
forward overlap sum: $\int\rho = \sum_{\mu\nu}P_{\mu\nu}S_{\mu\nu}$. -/
lemma integral_density_eq_forward {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : DensityConventions χ S) :
    hconv.integral (densityFunction χ (densityMatrix C)) =
      ∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S μ ν := by
  have hfun : densityFunction χ (densityMatrix C) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        (densityMatrix C μ ν) • (fun r => star (χ μ r) * χ ν r) := by
    funext r
    simp [densityFunction, Finset.sum_apply, mul_assoc]
  rw [hfun]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [map_smul]
  exact congrArg (fun z : ℂ => densityMatrix C μ ν * z) (hconv.overlap_pairing μ ν)

/-- The card's index order $\sum_{\mu\nu}P_{\mu\nu}S_{\nu\mu}$ agrees with the
forward order when the overlap is symmetric (real-basis convention). -/
lemma trace_sum_eq_two_mul_occ {n m : ℕ} (C : Fin n → Fin m → ℂ)
    (S : Fin n → Fin n → ℂ) (hsym : ∀ μ ν, S ν μ = S μ ν)
    (hn : OrbitalsNormalized C S) :
    (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S ν μ) = (2 * m : ℂ) := by
  calc
    (∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S ν μ)
        = ∑ μ : Fin n, ∑ ν : Fin n, densityMatrix C μ ν * S μ ν := by
            apply Finset.sum_congr rfl
            intro μ hμ
            apply Finset.sum_congr rfl
            intro ν hν
            rw [hsym]
    _ = (2 * m : ℂ) := forward_sum_eq_two_mul_occ C S hn

end CSDM
