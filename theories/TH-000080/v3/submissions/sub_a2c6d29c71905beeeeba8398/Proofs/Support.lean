/-
  Algebraic support lemmas for the Hückel population, bond-order, and energy
  identities.  The only structural input is the finite sum interchange; the
  orthonormality hypothesis is used by `population_sum_aux` through its diagonal
  normalization consequence.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

open scoped BigOperators

namespace HMOPOP

variable {ι ρ σ : Type*}

/-- Orthonormal Hückel orbitals are normalized: the diagonal of the overlap
matrix is one. -/
theorem orthonormal_normalized [Fintype ι] [Fintype ρ] [DecidableEq ι]
    {c : ι → ρ → ℂ} (h : orthonormal c) : normalized c := by
  intro i
  have hii : (∑ r, star (c i r) * c i r) = 1 := by
    simpa using h i i
  calc
    (∑ r, Complex.normSq (c i r))
        = (∑ r, (star (c i r) * c i r).re) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
          simp
    _ = ((∑ r, star (c i r) * c i r).re) := by
          rw [Complex.re_sum]
    _ = 1 := by rw [hii]; norm_num

/-- Orthonormality gives `∑_r q_r = N_π`: interchange the two finite sums and
use the normalization of each orbital. -/
theorem population_sum_aux [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (c : ι → ρ → ℂ) (n : ι → ℝ) (h : orthonormal c) :
    (∑ r, population c n r) = electronNumber n := by
  have hnorm : normalized c := orthonormal_normalized h
  unfold population electronNumber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ r, n i * Complex.normSq (c i r))
        = n i * (∑ r, Complex.normSq (c i r)) := by rw [Finset.mul_sum]
    _ = n i * 1 := by rw [hnorm i]
    _ = n i := mul_one _

/-- The Hückel energy identity: `E_π = α ∑_r q_r + 2β ∑_{r~s} p_{rs}`.
The proof distributes the occupation weight, interchanges the orbital and bond
sums, and uses the `1/2` in the bond-order definition. -/
theorem piEnergy_identity_aux [Fintype ι] [Fintype ρ] [Fintype σ] [DecidableEq ι]
    (α β : ℝ) (c : ι → ρ → ℂ) (n : ι → ℝ)
    (bondLeft bondRight : σ → ρ) (_hOrth : orthonormal c) :
    totalPiEnergy α β c n bondLeft bondRight =
      α * (∑ r, population c n r) +
        2 * β * bondOrderSum (bondOrder c n) bondLeft bondRight := by
  have hA : (∑ i, n i * (α * ∑ r, Complex.normSq (c i r))) =
      α * (∑ r, population c n r) := by
    calc
      (∑ i, n i * (α * ∑ r, Complex.normSq (c i r)))
          = ∑ i, α * (n i * ∑ r, Complex.normSq (c i r)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = α * (∑ i, n i * ∑ r, Complex.normSq (c i r)) := by
            rw [Finset.mul_sum]
      _ = α * (∑ i, ∑ r, n i * Complex.normSq (c i r)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = α * (∑ r, ∑ i, n i * Complex.normSq (c i r)) := by
            rw [Finset.sum_comm]
      _ = α * (∑ r, population c n r) := rfl
  have hB : (∑ i, n i * (β * ∑ e, pairOverlap c i (bondLeft e) (bondRight e))) =
      β * (∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
    calc
      (∑ i, n i * (β * ∑ e, pairOverlap c i (bondLeft e) (bondRight e)))
          = ∑ i, β * (n i * ∑ e, pairOverlap c i (bondLeft e) (bondRight e)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = β * (∑ i, n i * ∑ e, pairOverlap c i (bondLeft e) (bondRight e)) := by
            rw [Finset.mul_sum]
      _ = β * (∑ i, ∑ e, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = β * (∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
            rw [Finset.sum_comm]
  have hP : 2 * β * bondOrderSum (bondOrder c n) bondLeft bondRight =
      β * (∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
    unfold bondOrderSum bondOrder
    calc
      2 * β * (∑ e, (1 / 2 : ℝ) * ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e))
          = 2 * β * ((1 / 2 : ℝ) *
              ∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
            congr 1
            rw [Finset.mul_sum]
      _ = β * (∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
            ring
  unfold totalPiEnergy orbitalEnergy
  calc
    (∑ i, n i * (α * ∑ r, Complex.normSq (c i r) +
        β * ∑ e, pairOverlap c i (bondLeft e) (bondRight e)))
        = ∑ i, (n i * (α * ∑ r, Complex.normSq (c i r)) +
            n i * (β * ∑ e, pairOverlap c i (bondLeft e) (bondRight e))) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ i, n i * (α * ∑ r, Complex.normSq (c i r))) +
          (∑ i, n i * (β * ∑ e, pairOverlap c i (bondLeft e) (bondRight e))) := by
          rw [Finset.sum_add_distrib]
    _ = α * (∑ r, population c n r) +
          β * (∑ e, ∑ i, n i * pairOverlap c i (bondLeft e) (bondRight e)) := by
          rw [hA, hB]
    _ = α * (∑ r, population c n r) +
          2 * β * bondOrderSum (bondOrder c n) bondLeft bondRight := by
          rw [hP]

/-- For real coefficients the complex bond-order expression reduces to
`p_{rs} = ∑_i n_i c_{ri} c_{si}`. -/
theorem bondOrder_real_aux [Fintype ι]
    (c : ι → ρ → ℝ) (n : ι → ℝ) (r s : ρ) :
    bondOrder (realCoefficients c) n r s = ∑ i, n i * c i r * c i s := by
  unfold bondOrder pairOverlap realCoefficients
  rw [show (1 / 2 : ℝ) * ∑ i, n i *
      (star ((c i r : ℂ)) * (c i s : ℂ) + star ((c i s : ℂ)) * (c i r : ℂ)).re =
      ∑ i, n i * c i r * c i s by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.star_def, Complex.conj_ofReal]
    ring]

/-- Populations are nonnegative when all occupations are nonnegative. -/
theorem population_nonneg [Fintype ι]
    (c : ι → ρ → ℂ) (n : ι → ℝ) (hn : ∀ i, 0 ≤ n i) (r : ρ) :
    0 ≤ population c n r := by
  unfold population
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hn i) (Complex.normSq_nonneg (c i r))

/-- Definitional restatement of the free-valence formula, kept as an explicit
interface theorem. -/
theorem freeValence_formula [Fintype σ] [DecidableEq ρ]
    (p : ρ → ρ → ℝ) (bondLeft bondRight : σ → ρ) (r : ρ) :
    freeValence p bondLeft bondRight r =
      Real.sqrt 3 - incidentBondSum p bondLeft bondRight r := rfl

end HMOPOP
