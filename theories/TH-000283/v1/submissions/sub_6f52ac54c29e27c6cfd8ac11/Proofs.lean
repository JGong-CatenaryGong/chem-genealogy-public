import Definitions

/-!
# Siegert circular-Gaussian field and intensity correlations (TH-000283) — auxiliary proofs

Moment lemmas for a `Siegert.CircularGaussianField`:

* `Siegert.avg_ofReal_im`, `Siegert.ofReal_avg` — averages of real observables are real;
* `Siegert.fieldCorrelation_swap`, `Siegert.fieldCorrelation_self` — Hermitian symmetry and the
  equal-time value of the two-point field correlation;
* `Siegert.meanIntensityAt_stationary` — stationarity makes `⟨I(t)⟩` time independent;
* `Siegert.intensityCorrelation_eq` — the fourth-moment factorization
  `⟨I(t)I(t')⟩ = ⟨I(t)⟩⟨I(t')⟩ + |⟨E*(t)E(t')⟩|²`;
* `Siegert.norm_sq_fieldCorrelation_le` — the Cauchy–Schwarz bound
  `|⟨E*(t)E(t')⟩|² ≤ ⟨I(t)⟩⟨I(t')⟩`;
* toy ensembles showing that circularity, stationarity and Gaussianity cannot be dropped.
-/

namespace Siegert

section Model

variable {Ω : Type*}

/-- Pointwise expansion of the squared modulus of an affine combination of two complex numbers. -/
theorem normSq_sub_mul (a b c : ℂ) :
    ((Complex.normSq (a - c * b) : ℝ) : ℂ)
      = ((Complex.normSq a : ℝ) : ℂ) - star c * star (star a * b) - c * star (star b * a)
        + ((Complex.normSq c : ℝ) : ℂ) * ((Complex.normSq b : ℝ) : ℂ) := by
  simp only [← Complex.mul_conj]
  simp only [Complex.star_def, map_sub, map_mul, Complex.conj_conj]
  ring

/-- `z · z* = |z|²`, stated with the exported `‖·‖`. -/
theorem mul_star_eq_ofReal_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  calc z * star z = z * (starRingEnd ℂ) z := rfl
    _ = ((Complex.normSq z : ℝ) : ℂ) := Complex.mul_conj z
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]

/-- The ensemble average of a real observable has vanishing imaginary part. -/
theorem avg_ofReal_im (F : CircularGaussianField Ω) (X : Ω → ℝ) :
    (F.avg (fun ω => ((X ω : ℝ) : ℂ))).im = 0 := by
  have h := F.avg_conj (fun ω => ((X ω : ℝ) : ℂ))
  have hfun : (fun ω => star ((X ω : ℝ) : ℂ)) = (fun ω => ((X ω : ℝ) : ℂ)) := by
    funext ω; simp
  rw [hfun] at h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- The average of a real observable is the real number given by its real part. -/
theorem ofReal_avg (F : CircularGaussianField Ω) (X : Ω → ℝ) :
    (((F.avg (fun ω => ((X ω : ℝ) : ℂ))).re : ℝ) : ℂ) = F.avg (fun ω => ((X ω : ℝ) : ℂ)) := by
  apply Complex.ext
  · simp
  · simp [avg_ofReal_im F X]

/-- Hermitian symmetry of the two-point field correlation:
`⟨E*(t')E(t)⟩ = ⟨E*(t)E(t')⟩*`. -/
theorem fieldCorrelation_swap (F : CircularGaussianField Ω) (t t' : ℝ) :
    F.fieldCorrelation t' t = star (F.fieldCorrelation t t') := by
  unfold EnsembleField.fieldCorrelation rawCorrelation
  have hfun : (fun ω => star (F.field t' ω) * F.field t ω)
      = (fun ω => star (star (F.field t ω) * F.field t' ω)) := by
    funext ω; simp [star_mul]
  rw [hfun, F.avg_conj]

/-- The equal-time field correlation is the mean intensity:
`⟨E*(t)E(t)⟩ = ⟨I(t)⟩`. -/
theorem fieldCorrelation_self (F : CircularGaussianField Ω) (t : ℝ) :
    F.fieldCorrelation t t = (F.meanIntensityAt t : ℂ) := by
  unfold EnsembleField.fieldCorrelation rawCorrelation
  have hfun : (fun ω => star (F.field t ω) * F.field t ω)
      = (fun ω => ((F.intensity t ω : ℝ) : ℂ)) := by
    funext ω
    simp only [EnsembleField.intensity, rawIntensity]
    rw [mul_comm]
    exact Complex.mul_conj (F.field t ω)
  rw [hfun]
  rw [EnsembleField.meanIntensityAt_eq]
  exact (ofReal_avg F (F.intensity t)).symm

/-- Stationarity makes the mean intensity independent of time: `⟨I(t)⟩ = ⟨I⟩`. -/
theorem meanIntensityAt_stationary (F : CircularGaussianField Ω) (t : ℝ) :
    F.meanIntensityAt t = F.meanIntensity := by
  have h : F.fieldCorrelation t t = F.fieldCorrelation 0 0 := by
    have hs := F.fieldCorrelation_stationary t 0 0
    simpa using hs
  rw [fieldCorrelation_self, fieldCorrelation_self] at h
  exact Complex.ofReal_injective h

/-- The mean intensity is nonnegative. -/
theorem meanIntensityAt_nonneg (F : CircularGaussianField Ω) (t : ℝ) :
    0 ≤ F.meanIntensityAt t :=
  F.avg_nonneg (F.intensity t) (fun _ => Complex.normSq_nonneg _)

/-- Stationarity rewritten as a statement about delays:
`⟨E*(t)E(t')⟩ = ⟨E*(0)E(t'-t)⟩`. -/
theorem fieldCorrelation_of_delay (F : CircularGaussianField Ω) (t t' : ℝ) :
    F.fieldCorrelation t t' = F.fieldCorrelation 0 (t' - t) := by
  have hs := F.fieldCorrelation_stationary t 0 (t' - t)
  simpa using hs

/-- **Circular-Gaussian fourth-moment factorization.**
`⟨I(t) I(t')⟩ = ⟨I(t)⟩ ⟨I(t')⟩ + |⟨E*(t) E(t')⟩|²`.

The proof rewrites `I = E*E` pointwise, applies the Wick factorization of
`Siegert.CircularGaussianField.wick` and then uses Hermitian symmetry of the two-point
correlation together with `z · z* = |z|²`. -/
theorem intensityCorrelation_eq (F : CircularGaussianField Ω) (t t' : ℝ) :
    F.intensityCorrelation t t'
      = F.meanIntensityAt t * F.meanIntensityAt t' + ‖F.fieldCorrelation t t'‖ ^ 2 := by
  have hfun : (fun ω => ((F.intensity t ω * F.intensity t' ω : ℝ) : ℂ))
      = (fun ω => star (F.field t ω) * F.field t ω * (star (F.field t' ω) * F.field t' ω)) := by
    funext ω
    simp only [EnsembleField.intensity, rawIntensity, Complex.ofReal_mul]
    rw [← Complex.mul_conj (F.field t ω), ← Complex.mul_conj (F.field t' ω)]
    simp only [Complex.star_def]
    ring
  unfold EnsembleField.intensityCorrelation
  rw [hfun, F.fourth_moment_factorization t t t' t']
  rw [fieldCorrelation_self F t, fieldCorrelation_self F t', fieldCorrelation_swap F t t']
  have hnorm : F.fieldCorrelation t t' * star (F.fieldCorrelation t t')
      = ((‖F.fieldCorrelation t t'‖ ^ 2 : ℝ) : ℂ) :=
    mul_star_eq_ofReal_norm_sq (F.fieldCorrelation t t')
  rw [hnorm, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- The factorization with the time-independent mean intensity. -/
theorem intensityCorrelation_eq_meanIntensity (F : CircularGaussianField Ω) (t t' : ℝ) :
    F.intensityCorrelation t t'
      = F.meanIntensity * F.meanIntensity + ‖F.fieldCorrelation t t'‖ ^ 2 := by
  rw [intensityCorrelation_eq, meanIntensityAt_stationary, meanIntensityAt_stationary]

/-- Stationarity of the intensity correlation, derived from the field stationarity and the
fourth-moment factorization. -/
theorem intensityCorrelation_stationary (F : CircularGaussianField Ω) (s t t' : ℝ) :
    F.intensityCorrelation (t + s) (t' + s) = F.intensityCorrelation t t' := by
  rw [intensityCorrelation_eq_meanIntensity, intensityCorrelation_eq_meanIntensity,
    F.fieldCorrelation_stationary]

/-- Averaging the squared modulus of `E(t) - c·E(t')` gives the quadratic form
`⟨I(t)⟩ - c*·⟨E*(t)E(t')⟩* - c·⟨E*(t)E(t')⟩ + |c|²⟨I(t')⟩`. -/
theorem avg_normSq_sub (F : CircularGaussianField Ω) (t t' : ℝ) (c : ℂ) :
    F.avg (fun ω => ((Complex.normSq (F.field t ω - c * F.field t' ω) : ℝ) : ℂ))
      = (F.meanIntensityAt t : ℂ) - star c * star (F.fieldCorrelation t t')
        - c * F.fieldCorrelation t t'
        + ((Complex.normSq c : ℝ) : ℂ) * (F.meanIntensityAt t' : ℂ) := by
  let A : Ω → ℂ := fun ω => ((Complex.normSq (F.field t ω) : ℝ) : ℂ)
  let B : Ω → ℂ := fun ω => -(star c * star (star (F.field t ω) * F.field t' ω))
  let C : Ω → ℂ := fun ω => -(c * star (star (F.field t' ω) * F.field t ω))
  let D : Ω → ℂ := fun ω => ((Complex.normSq c : ℝ) : ℂ) * ((Complex.normSq (F.field t' ω) : ℝ) : ℂ)
  have hpt : (fun ω => ((Complex.normSq (F.field t ω - c * F.field t' ω) : ℝ) : ℂ))
      = (fun ω => A ω + (B ω + (C ω + D ω))) := by
    funext ω
    dsimp only [A, B, C, D]
    rw [normSq_sub_mul]
    ring
  rw [hpt]
  have hsplit : F.avg (fun ω => A ω + (B ω + (C ω + D ω)))
      = F.avg A + (F.avg B + (F.avg C + F.avg D)) := by
    rw [F.avg_add A (fun ω => B ω + (C ω + D ω)), F.avg_add B (fun ω => C ω + D ω),
      F.avg_add C D]
  rw [hsplit]
  have hA : F.avg A = (F.meanIntensityAt t : ℂ) := by
    rw [EnsembleField.meanIntensityAt_eq]
    exact (ofReal_avg F (F.intensity t)).symm
  have hB : F.avg B = -(star c * star (F.fieldCorrelation t t')) := by
    have hfun : B = (fun ω => (-star c) * star (star (F.field t ω) * F.field t' ω)) := by
      funext ω; dsimp only [B]; ring
    rw [hfun, F.avg_smul (-star c) (fun ω => star (star (F.field t ω) * F.field t' ω)),
      F.avg_conj]
    have hcorr : F.avg (fun ω => star (F.field t ω) * F.field t' ω) = F.fieldCorrelation t t' := rfl
    rw [hcorr, neg_mul]
  have hC : F.avg C = -(c * F.fieldCorrelation t t') := by
    have hfun : C = (fun ω => (-c) * star (star (F.field t' ω) * F.field t ω)) := by
      funext ω; dsimp only [C]; ring
    rw [hfun, F.avg_smul (-c) (fun ω => star (star (F.field t' ω) * F.field t ω)), F.avg_conj]
    have hcorr : F.avg (fun ω => star (F.field t' ω) * F.field t ω) = F.fieldCorrelation t' t := rfl
    rw [hcorr, fieldCorrelation_swap F t t', star_star, neg_mul]
  have hD : F.avg D = ((Complex.normSq c : ℝ) : ℂ) * (F.meanIntensityAt t' : ℂ) := by
    rw [F.avg_smul ((Complex.normSq c : ℝ) : ℂ)
      (fun ω => ((Complex.normSq (F.field t' ω) : ℝ) : ℂ))]
    congr 1
    rw [EnsembleField.meanIntensityAt_eq]
    exact (ofReal_avg F (F.intensity t')).symm
  rw [hA, hB, hC, hD]
  ring

/-- **Cauchy–Schwarz bound for the field correlation:**
`|⟨E*(t)E(t')⟩|² ≤ ⟨I(t)⟩·⟨I(t')⟩`.

Obtained by minimizing the nonnegative quadratic form
`⟨|E(t) - c·E(t')|²⟩` at `c = ⟨E*(t)E(t')⟩* / ⟨I(t')⟩`. -/
theorem norm_sq_fieldCorrelation_le (F : CircularGaussianField Ω) (t t' : ℝ) :
    ‖F.fieldCorrelation t t'‖ ^ 2 ≤ F.meanIntensityAt t * F.meanIntensityAt t' := by
  have hI' : 0 < F.meanIntensityAt t' := by
    rw [meanIntensityAt_stationary]
    exact F.meanIntensityAt_zero_pos
  have hne : (F.meanIntensityAt t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hI')
  set Cc : ℂ := F.fieldCorrelation t t'
  set c : ℂ := star Cc / (F.meanIntensityAt t' : ℂ)
  have hnonneg : 0 ≤ (F.avg (fun ω => ((Complex.normSq (F.field t ω - c * F.field t' ω) : ℝ) : ℂ))).re :=
    F.avg_nonneg _ (fun ω => Complex.normSq_nonneg _)
  rw [avg_normSq_sub F t t' c] at hnonneg
  have hcC : c * Cc = ((‖Cc‖ ^ 2 / F.meanIntensityAt t' : ℝ) : ℂ) := by
    have h1 : c * Cc = (Cc * star Cc) / (F.meanIntensityAt t' : ℂ) := by
      simp only [c]
      ring
    rw [h1, mul_star_eq_ofReal_norm_sq]
    push_cast
    ring
  have hstar_cC : star c * star Cc = ((‖Cc‖ ^ 2 / F.meanIntensityAt t' : ℝ) : ℂ) := by
    have h1 : star c * star Cc = star (c * Cc) := by
      rw [← star_mul, mul_comm Cc c]
    rw [h1, hcC]
    simp
  have hnorm_c : ((Complex.normSq c : ℝ) : ℂ)
      = ((‖Cc‖ ^ 2 / (F.meanIntensityAt t') ^ 2 : ℝ) : ℂ) := by
    have h1 : Complex.normSq c
        = Complex.normSq (star Cc) / (F.meanIntensityAt t' * F.meanIntensityAt t') := by
      simp only [c, Complex.normSq_div, Complex.normSq_ofReal]
    have hconj : Complex.normSq (star Cc) = ‖Cc‖ ^ 2 := by
      rw [Complex.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hconj]
    push_cast
    ring
  rw [hstar_cC, hcC, hnorm_c] at hnonneg
  have hcalc : (F.meanIntensityAt t : ℂ) - ((‖Cc‖ ^ 2 / F.meanIntensityAt t' : ℝ) : ℂ)
      - ((‖Cc‖ ^ 2 / F.meanIntensityAt t' : ℝ) : ℂ)
      + ((‖Cc‖ ^ 2 / (F.meanIntensityAt t') ^ 2 : ℝ) : ℂ) * (F.meanIntensityAt t' : ℂ)
      = ((F.meanIntensityAt t - ‖Cc‖ ^ 2 / F.meanIntensityAt t' : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [hcalc, Complex.ofReal_re] at hnonneg
  have hle : ‖Cc‖ ^ 2 / F.meanIntensityAt t' ≤ F.meanIntensityAt t := by linarith
  exact (div_le_iff₀ hI').mp hle

end Model

/-! ### Toy ensembles outside the model class -/

/-- The four-phase toy field has zero mean. -/
theorem phaseField_mean_zero (t : ℝ) : phaseField.avg (phaseField.field t) = 0 := by
  simp [phaseField]

/-- The four-phase toy field is circular at second order: `⟨E(t)E(t')⟩ = 0`. -/
theorem phaseField_circular (t t' : ℝ) : phaseField.pseudoCorrelation t t' = 0 := by
  simp [phaseField, EnsembleField.pseudoCorrelation, rawPseudoCorrelation]

/-- The four-phase toy field is stationary: its two-point correlation is translation invariant. -/
theorem phaseField_stationary (s t t' : ℝ) :
    phaseField.fieldCorrelation (t + s) (t' + s) = phaseField.fieldCorrelation t t' := by
  simp [phaseField, EnsembleField.fieldCorrelation, rawCorrelation]

/-- The two-point correlation of the four-phase toy field is `1` at every pair of times. -/
theorem phaseField_fieldCorrelation (t t' : ℝ) : phaseField.fieldCorrelation t t' = 1 := by
  simp [phaseField, EnsembleField.fieldCorrelation, rawCorrelation]
  norm_num

/-- The mean intensity of the four-phase toy field is `1`. -/
theorem phaseField_meanIntensity (t : ℝ) : phaseField.meanIntensityAt t = 1 := by
  simp [phaseField, EnsembleField.meanIntensityAt, EnsembleField.intensity, rawIntensity]
  norm_num

/-- The intensity correlation of the four-phase toy field is `1` at every pair of times. -/
theorem phaseField_intensityCorrelation (t t' : ℝ) :
    phaseField.intensityCorrelation t t' = 1 := by
  simp [phaseField, EnsembleField.intensityCorrelation, EnsembleField.intensity, rawIntensity]
  norm_num

/-- The circular-Gaussian fourth-moment factorization fails for the four-phase toy field:
`⟨E*EEE⟩ = 1` while the Wick right-hand side equals `2`. -/
theorem phaseField_wick_fails :
    ¬ (∀ t₁ t₂ t₃ t₄ : ℝ,
        phaseField.avg (fun ω => star (phaseField.field t₁ ω) * phaseField.field t₂ ω
          * (star (phaseField.field t₃ ω) * phaseField.field t₄ ω))
        = phaseField.fieldCorrelation t₁ t₂ * phaseField.fieldCorrelation t₃ t₄
          + phaseField.fieldCorrelation t₁ t₄ * phaseField.fieldCorrelation t₃ t₂) := by
  intro h
  have h0 := h 0 0 0 0
  rw [phaseField_fieldCorrelation] at h0
  simp [phaseField] at h0
  norm_num at h0

/-- The two-phase toy field has zero mean. -/
theorem signField_mean_zero (t : ℝ) : signField.avg (signField.field t) = 0 := by
  simp [signField]

/-- The two-phase toy field is stationary. -/
theorem signField_stationary (s t t' : ℝ) :
    signField.fieldCorrelation (t + s) (t' + s) = signField.fieldCorrelation t t' := by
  simp [signField, EnsembleField.fieldCorrelation, rawCorrelation]

/-- The two-phase toy field is **not** circular: `⟨E(t)E(t')⟩ = 1 ≠ 0`. -/
theorem signField_not_circular (t t' : ℝ) : signField.pseudoCorrelation t t' ≠ 0 := by
  simp [signField, EnsembleField.pseudoCorrelation, rawPseudoCorrelation]

/-- The two-point correlation of the two-phase toy field is `1`. -/
theorem signField_fieldCorrelation (t t' : ℝ) : signField.fieldCorrelation t t' = 1 := by
  simp [signField, EnsembleField.fieldCorrelation, rawCorrelation]

/-- The mean intensity of the two-phase toy field is `1`. -/
theorem signField_meanIntensity (t : ℝ) : signField.meanIntensityAt t = 1 := by
  simp [signField, EnsembleField.meanIntensityAt, EnsembleField.intensity, rawIntensity]

/-- The intensity correlation of the two-phase toy field is `1`. -/
theorem signField_intensityCorrelation (t t' : ℝ) :
    signField.intensityCorrelation t t' = 1 := by
  simp [signField, EnsembleField.intensityCorrelation, EnsembleField.intensity, rawIntensity]

/-- The drifting toy field has zero mean. -/
theorem driftField_mean_zero (t : ℝ) : driftField.avg (driftField.field t) = 0 := by
  simp [driftField]

/-- The drifting toy field is **not** stationary. -/
theorem driftField_not_stationary :
    ¬ (∀ s t t' : ℝ, driftField.fieldCorrelation (t + s) (t' + s)
        = driftField.fieldCorrelation t t') := by
  intro h
  have h0 := h 1 0 0
  simp [driftField, EnsembleField.fieldCorrelation, rawCorrelation] at h0
  norm_num at h0

end Siegert
