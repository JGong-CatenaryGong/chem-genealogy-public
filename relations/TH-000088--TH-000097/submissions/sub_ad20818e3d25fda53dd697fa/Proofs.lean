/-
  Proofs of the bridge lemmas: the induced model's moments, and the composition of the
  right-side ordering theorem with the left-side sum-rule normalization.
-/
import Definitions

namespace ChemRelation

open TRK

/-- The induced model's total amplitude is exactly the left sum-rule kernel. -/
theorem induced_totalAmplitude {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hW : 0 < dipoleWeight E x n) :
    (inducedModel E x n hgap hnd hW).totalAmplitude = dipoleWeight E x n := rfl

/-- Under the nondegenerate-coupling bridge, the induced model's first lifetime moment is the
sum of squared transition matrix elements out of `n`. -/
theorem induced_firstMoment {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hW : 0 < dipoleWeight E x n) :
    (inducedModel E x n hgap hnd hW).firstMoment = ∑ k, x k n ^ 2 := by
  change (∑ k, spectralAmplitude E x n k * spectralLifetime E n k) = ∑ k, x k n ^ 2
  apply Finset.sum_congr rfl
  intro k _
  show spectralAmplitude E x n k * spectralLifetime E n k = x k n ^ 2
  unfold spectralAmplitude spectralLifetime
  by_cases hk : E k = E n
  · simp [hk, hnd k hk]
  · have hne : E k - E n ≠ 0 := sub_ne_zero.mpr hk
    simp only [hk, ite_false]
    field_simp [hne]

/-- The induced model's second moment is the spectral sum `∑ aₖ τₖ²`. -/
theorem induced_secondMoment {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hW : 0 < dipoleWeight E x n) :
    (inducedModel E x n hgap hnd hW).secondMoment =
      ∑ k, spectralAmplitude E x n k * (spectralLifetime E n k) ^ 2 := rfl

/-- Composition: the right-side ordering theorem `τ_A ≤ τ_I`, applied to the induced model and
normalized by the left sum rule, yields the spectral Cauchy–Schwarz inequality
`(∑ x²)² ≤ (∑ ΔE x²) (∑ a τ²)`. -/
theorem spectral_cauchy_schwarz {N : ℕ} {me hbarSq : ℝ} {E : Fin N → ℝ}
    {x : Fin N → Fin N → ℝ} {n : Fin N} (hme : 0 < me) (hh : 0 < hbarSq)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hcanon : CanonicalCommutator me hbarSq E x n) :
    (∑ k, x k n ^ 2) ^ 2 ≤ dipoleWeight E x n *
      (∑ k, spectralAmplitude E x n k * (spectralLifetime E n k) ^ 2) := by
  have hW : 0 < dipoleWeight E x n := dipoleWeight_pos_of_canonical hme hh hcanon
  set M := inducedModel E x n hgap hnd hW with hM
  have hA : M.totalAmplitude = dipoleWeight E x n := induced_totalAmplitude E x n hgap hnd hW
  have hF : M.firstMoment = ∑ k, x k n ^ 2 := induced_firstMoment E x n hgap hnd hW
  have hS : M.secondMoment =
      ∑ k, spectralAmplitude E x n k * (spectralLifetime E n k) ^ 2 :=
    induced_secondMoment E x n hgap hnd hW
  have hle : M.tauA ≤ M.tauI := M.tauA_le_tauI
  rw [FLTMOM.MultiexponentialDecay.tauA, FLTMOM.MultiexponentialDecay.tauI_eq_closed_form] at hle
  change M.firstMoment / M.totalAmplitude ≤ M.secondMoment / M.firstMoment at hle
  rw [hA, hF, hS] at hle
  have hSpos : 0 < ∑ k, x k n ^ 2 := by
    rw [← hF]
    exact M.firstMoment_pos
  rw [div_le_div_iff₀ hW hSpos] at hle
  nlinarith [hle]

end ChemRelation
