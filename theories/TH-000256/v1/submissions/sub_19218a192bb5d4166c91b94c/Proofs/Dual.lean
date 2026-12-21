import Proofs.Basis

/-! # Biorthogonality of the canonical dual basis -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace RDM1

variable {R : Type*} [MeasurableSpace R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reversed pairing with the canonical dual gives `S * S⁻¹ = 1` for the integral overlap. -/
theorem canonicalDual_reversed_pairing {μ : Measure R}
    (χ : ι → R → ℂ)
    (hInt : ∀ ν ρ : ι, Integrable (fun r => conj (χ ν r) * χ ρ r) μ)
    (hdet : IsUnit (overlapMatrix μ χ).det) (μidx ν : ι) :
    ∫ r, conj (χ ν r) * canonicalDual (overlapMatrix μ χ) χ μidx r ∂μ =
      (1 : Matrix ι ι ℂ) ν μidx := by
  have hInt' : ∀ ρ ∈ Finset.univ,
      Integrable (fun r => (conj (χ ν r) * χ ρ r) * (overlapMatrix μ χ)⁻¹ ρ μidx) μ := by
    intro ρ _
    exact (hInt ν ρ).mul_const _
  unfold canonicalDual
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum Finset.univ hInt']
  simp_rw [integral_mul_const]
  change (∑ ρ, overlapMatrix μ χ ν ρ * (overlapMatrix μ χ)⁻¹ ρ μidx) = (1 : Matrix ι ι ℂ) ν μidx
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv (overlapMatrix μ χ) hdet]

/-- The canonical dual satisfies the card's biorthogonality relation
$∫(\tildeχ^\mu)^*χ_\nu=δ^\mu_\nu$. -/
theorem canonicalDual_biorthogonal {μ : Measure R}
    (χ : ι → R → ℂ)
    (hInt : ∀ ν ρ : ι, Integrable (fun r => conj (χ ν r) * χ ρ r) μ)
    (hdet : IsUnit (overlapMatrix μ χ).det) (μidx ν : ι) :
    ∫ r, conj (canonicalDual (overlapMatrix μ χ) χ μidx r) * χ ν r ∂μ =
      (1 : Matrix ι ι ℂ) μidx ν := by
  have hrev := canonicalDual_reversed_pairing χ hInt hdet μidx ν
  have hconj := congr_arg conj hrev
  rw [← integral_conj] at hconj
  simpa [Matrix.one_apply, mul_comm, eq_comm] using hconj

end RDM1
