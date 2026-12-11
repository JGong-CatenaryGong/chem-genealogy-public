/-
  Bridge layer: symbol mapping and the induced right-side model.

  The left side (TRK, TH-000088) supplies a Hermitian position matrix `x` in an energy
  eigenbasis and the diagonal spectral weights `(E k - E n) * (x k n)^2`.  The right side
  (FLTMOM, TH-000097) supplies the finite nonnegative multiexponential decay and its lifetime
  moments.  The bridge reads the left spectral weights as the right amplitudes and the
  reciprocal transition gaps as the right lifetimes.  Both readings are explicit hypotheses
  (`GroundStateGaps`, `NondegenerateCoupling`); they are recorded as bridge premises in
  `report.json`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic

namespace ChemRelation

open TRK

/-- Bridge premise BP1: the reference level `n` is a ground state, so every transition gap
`E k - E n` is nonnegative and the left spectral weights are nonnegative. -/
def GroundStateGaps {N : ℕ} (E : Fin N → ℝ) (n : Fin N) : Prop :=
  ∀ k, E n ≤ E k

/-- Bridge premise BP3: degenerate partners of `n` carry no coupling, so the zero-gap terms
do not contribute to the moments (`x n n = 0` is the typical special case). -/
def NondegenerateCoupling {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N) : Prop :=
  ∀ k, E k = E n → x k n = 0

/-- Symbol mapping, amplitude side: the left oscillator weight `(E k - E n) |x k n|²`
becomes a right-side amplitude. -/
noncomputable def spectralAmplitude {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n k : Fin N) : ℝ :=
  (E k - E n) * (x k n) ^ 2

/-- Symbol mapping, lifetime side: the reciprocal transition gap `1/(E k - E n)` becomes a
right-side lifetime; degenerate partners of `n` get the harmless value `1` because their
amplitude is zero by `NondegenerateCoupling`. -/
noncomputable def spectralLifetime {N : ℕ} (E : Fin N → ℝ) (n k : Fin N) : ℝ :=
  if E k = E n then 1 else (E k - E n)⁻¹

theorem spectralAmplitude_nonneg {N : ℕ} {E : Fin N → ℝ} {x : Fin N → Fin N → ℝ} {n : Fin N}
    (hgap : GroundStateGaps E n) (k : Fin N) : 0 ≤ spectralAmplitude E x n k := by
  unfold spectralAmplitude
  exact mul_nonneg (sub_nonneg.mpr (hgap k)) (sq_nonneg _)

theorem spectralLifetime_pos {N : ℕ} {E : Fin N → ℝ} {n : Fin N}
    (hgap : GroundStateGaps E n) (k : Fin N) : 0 < spectralLifetime E n k := by
  unfold spectralLifetime
  by_cases hk : E k = E n
  · simp [hk]
  · have hlt : E n < E k := lt_of_le_of_ne (hgap k) (Ne.symm hk)
    simp only [hk, ite_false]
    exact inv_pos.mpr (sub_pos.mpr hlt)

/-- The right-side model induced by the left spectral data.  Its amplitude vector is the
oscillator-weight vector; its total amplitude is the left sum-rule kernel
`TRK.dipoleWeight`. -/
noncomputable def inducedModel {N : ℕ} (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N)
    (hgap : GroundStateGaps E n) (hnd : NondegenerateCoupling E x n)
    (hW : 0 < dipoleWeight E x n) : FLTMOM.MultiexponentialDecay N where
  a := spectralAmplitude E x n
  τ := spectralLifetime E n
  ha := spectralAmplitude_nonneg hgap
  hτ := spectralLifetime_pos hgap
  hA := by simpa [spectralAmplitude, dipoleWeight] using hW

/-- The canonical double-commutator input fixes the sum-rule kernel to `ℏ²/(2 mₑ)`. -/
theorem dipoleWeight_eq_of_canonical {N : ℕ} {me hbarSq : ℝ} {E : Fin N → ℝ}
    {x : Fin N → Fin N → ℝ} {n : Fin N} (hcanon : CanonicalCommutator me hbarSq E x n)
    (hme : me ≠ 0) : dipoleWeight E x n = hbarSq / (2 * me) := by
  unfold CanonicalCommutator doubleCommutatorDiag at hcanon
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp at hcanon ⊢
  linarith

/-- Positivity of the sum-rule kernel, discharged by the left-side canonical commutator
together with positive `mₑ` and `ℏ²`. -/
theorem dipoleWeight_pos_of_canonical {N : ℕ} {me hbarSq : ℝ} {E : Fin N → ℝ}
    {x : Fin N → Fin N → ℝ} {n : Fin N} (hme : 0 < me) (hh : 0 < hbarSq)
    (hcanon : CanonicalCommutator me hbarSq E x n) : 0 < dipoleWeight E x n := by
  rw [dipoleWeight_eq_of_canonical hcanon (ne_of_gt hme)]
  positivity

end ChemRelation
