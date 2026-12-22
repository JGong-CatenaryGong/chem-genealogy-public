import Definitions
import Mathlib.Tactic.Ring

/-!
# Algebraic structure of the single-determinant 2-RDM

This module proves the structural identities of the card's explicit 2-RDM sum:
the direct/exchange split, the factorization into products of the 1-RDM, the
exchange antisymmetry, Hermiticity, the vanishing of the `i = j` terms (and hence
the off-diagonal sum form), the vanishing second-order cumulant, and
nonnegativity of the diagonal pair density.

本模块证明卡片显式 2-RDM 求和的结构恒等式：直接/交换分解、分解为 1-RDM 乘积、
交换反对称性、厄米性、`i=j` 项相消（从而得到非对角和形式）、二阶累积量为零，
以及对角电子对密度的非负性。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

variable {X : Type*} {N : ℕ}

/-- Complex conjugation reverses the arguments of the 1-RDM. -/
theorem gamma1_conj_swap (φ : Fin N → X → ℂ) (r r' : X) :
    conj (gamma1 φ r r') = gamma1 φ r' r := by
  unfold gamma1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-- The diagonal of the complex 1-RDM is the real electron density. -/
theorem gamma1_diagonal (φ : Fin N → X → ℂ) (r : X) :
    gamma1 φ r r = (density φ r : ℂ) := by
  unfold gamma1 density
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa using Complex.conj_mul' (φ i r)

/-- The card's direct-minus-exchange double sum is the difference of the direct
and exchange pieces. -/
theorem gamma2_eq_direct_sub_exchange (φ : Fin N → X → ℂ)
    (r1 r2 r1' r2' : X) :
    gamma2 φ r1 r2 r1' r2' =
      gamma2Direct φ r1 r2 r1' r2' - gamma2Exchange φ r1 r2 r1' r2' := by
  unfold gamma2 gamma2Direct gamma2Exchange
  simp_rw [Finset.sum_sub_distrib]

/-- The direct piece factors into the 1-RDM at the two electron coordinates. -/
theorem gamma2Direct_eq (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2Direct φ r1 r2 r1' r2' =
      gamma1 φ r1' r1 * gamma1 φ r2' r2 := by
  unfold gamma2Direct gamma1
  calc
    (∑ i, ∑ j, conj (φ i r1') * conj (φ j r2') * φ i r1 * φ j r2)
        = ∑ i, (conj (φ i r1') * φ i r1) * ∑ j, (conj (φ j r2') * φ j r2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, conj (φ i r1') * φ i r1) * (∑ j, conj (φ j r2') * φ j r2) := by
      rw [Finset.sum_mul]

/-- The exchange piece factors into the crossed 1-RDM products. -/
theorem gamma2Exchange_eq (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2Exchange φ r1 r2 r1' r2' =
      gamma1 φ r1' r2 * gamma1 φ r2' r1 := by
  unfold gamma2Exchange gamma1
  calc
    (∑ i, ∑ j, conj (φ i r1') * conj (φ j r2') * φ j r1 * φ i r2)
        = ∑ i, (conj (φ i r1') * φ i r2) * ∑ j, (conj (φ j r2') * φ j r1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, conj (φ i r1') * φ i r2) * (∑ j, conj (φ j r2') * φ j r1) := by
      rw [Finset.sum_mul]

/-- Factorization of the single-determinant 2-RDM into antisymmetrized products
of the 1-RDM. -/
theorem gamma2_eq_factor (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2 φ r1 r2 r1' r2' =
      gamma1 φ r1' r1 * gamma1 φ r2' r2 -
        gamma1 φ r1' r2 * gamma1 φ r2' r1 := by
  rw [gamma2_eq_direct_sub_exchange, gamma2Direct_eq, gamma2Exchange_eq]

/-- Exchange antisymmetry in the first pair of arguments. -/
theorem gamma2_antisymm (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2 φ r1 r2 r1' r2' = - gamma2 φ r2 r1 r1' r2' := by
  rw [gamma2_eq_factor, gamma2_eq_factor]
  ring

/-- Hermiticity: the 2-RDM at `(r1,r2;r1',r2')` is the conjugate of the kernel
with the two argument pairs interchanged. -/
theorem gamma2_hermitian (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2 φ r1 r2 r1' r2' = conj (gamma2 φ r1' r2' r1 r2) := by
  rw [gamma2_eq_factor, gamma2_eq_factor]
  rw [map_sub, map_mul, map_mul]
  rw [gamma1_conj_swap, gamma1_conj_swap, gamma1_conj_swap, gamma1_conj_swap]
  ring

/-- The second-order cumulant vanishes: a single determinant has no correlation
beyond the exchange term. -/
theorem twoCumulant_eq_zero (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    twoCumulant φ r1 r2 r1' r2' = 0 := by
  unfold twoCumulant
  rw [gamma2_eq_factor]
  ring

/-- Each `i = j` summand of the 2-RDM cancels. -/
theorem gamma2_diagTerm_zero (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X)
    (i : Fin N) :
    gamma2Term φ r1 r2 r1' r2' i i = 0 := by
  unfold gamma2Term
  ring

/-- The full diagonal part of the 2-RDM sum vanishes, i.e. the sum of the
`i = j` summands is zero. -/
theorem gamma2_diag_terms_cancel (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    (∑ i, gamma2Term φ r1 r2 r1' r2' i i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact gamma2_diagTerm_zero φ r1 r2 r1' r2' i

/-- Removing the vanishing `i = j` terms leaves the off-diagonal double sum. -/
theorem gamma2_eq_offdiag_sum (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) :
    gamma2 φ r1 r2 r1' r2' =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i),
        gamma2Term φ r1 r2 r1' r2' i j := by
  unfold gamma2 gamma2Term
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_subset (Finset.filter_subset (fun j : Fin N => j ≠ i) Finset.univ)]
  intro j _ hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
  subst hj
  ring

/-- The diagonal of the complex 2-RDM equals the real pair density
`ρ(r1)ρ(r2) - |γ1(r1,r2)|²`. -/
theorem gamma2_diagonal (φ : Fin N → X → ℂ) (r1 r2 : X) :
    gamma2 φ r1 r2 r1 r2 = (pairDensity φ r1 r2 : ℂ) := by
  rw [gamma2_eq_factor, gamma1_diagonal, gamma1_diagonal]
  rw [← gamma1_conj_swap φ r1 r2]
  unfold pairDensity
  push_cast
  rw [Complex.mul_conj']

/-- Norm bound for the 1-RDM in terms of the occupied orbitals. -/
theorem norm_gamma1_le (φ : Fin N → X → ℂ) (r r' : X) :
    ‖gamma1 φ r r'‖ ≤ ∑ i, ‖φ i r‖ * ‖φ i r'‖ := by
  unfold gamma1
  calc
    ‖∑ i, conj (φ i r) * φ i r'‖ ≤ ∑ i, ‖conj (φ i r) * φ i r'‖ :=
      norm_sum_le _ _
    _ = ∑ i, ‖φ i r‖ * ‖φ i r'‖ := by simp

/-- The diagonal pair density of a single determinant is pointwise nonnegative.
This is the finite Cauchy-Schwarz inequality applied to the 1-RDM factorization. -/
theorem pairDensity_nonneg (φ : Fin N → X → ℂ) (r1 r2 : X) :
    0 ≤ pairDensity φ r1 r2 := by
  have h1 : ‖gamma1 φ r1 r2‖ ≤ ∑ i, ‖φ i r1‖ * ‖φ i r2‖ :=
    norm_gamma1_le φ r1 r2
  have h2 : (∑ i, ‖φ i r1‖ * ‖φ i r2‖) ^ 2 ≤
      (∑ i, ‖φ i r1‖ ^ 2) * (∑ i, ‖φ i r2‖ ^ 2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i => ‖φ i r1‖) (fun i => ‖φ i r2‖))
  have h3 : ‖gamma1 φ r1 r2‖ ^ 2 ≤ (∑ i, ‖φ i r1‖ * ‖φ i r2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold pairDensity density
  nlinarith

end RDM2
