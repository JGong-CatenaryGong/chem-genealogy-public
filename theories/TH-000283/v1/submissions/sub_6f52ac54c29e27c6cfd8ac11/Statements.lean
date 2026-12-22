import Proofs

/-!
# Siegert circular-Gaussian field and intensity correlations (TH-000283) — main statements

Main results, in the order of the Theory Card:

* `Siegert.g2_eq_one_add_norm_sq_g1` — **primary theorem**: `g²(τ) = 1 + |g¹(τ)|²` for every delay;
* `Siegert.intensityCorrelation_eq` (in `Proofs.lean`) — the fourth-moment factorization
  `⟨I(t)I(t+τ)⟩ = ⟨I⟩² + |⟨E*(t)E(t+τ)⟩|²`;
* `Siegert.g1_time_independent`, `Siegert.g2_time_independent` — stationarity makes the
  correlations independent of the reference time;
* `Siegert.g1_zero_delay`, `Siegert.g2_zero_delay_eq_two`, `Siegert.norm_g1_le_one`,
  `Siegert.g2_bounds` — consequences: full coherence at zero delay, `|g¹| ≤ 1`, `1 ≤ g² ≤ 2`;
* `Siegert.ideal_baseline_coherence_forced` — the experimental form `g² = B + β|g¹|²` is compatible
  with the ideal theorem only for `B = 1` and `β = 1` (unless `|g¹|` is constant);
* `Siegert.siegert_of_moment_data` — unpacking/instantiation theorem with every hypothesis explicit;
* `Siegert.phaseField_siegert_fails`, `Siegert.signField_siegert_fails`,
  `Siegert.driftField_siegert_fails` — the circular-Gaussian, circularity and stationarity
  hypotheses cannot be dropped.
-/

namespace Siegert

section Main

variable {Ω : Type*}

/-- **Main theorem (Siegert relation).** For a stationary, zero-mean, circular complex Gaussian
field with `0 < ⟨I⟩`,

`g²(τ) = ⟨I(t)I(t+τ)⟩/⟨I⟩² = 1 + |⟨E*(t)E(t+τ)⟩/⟨I⟩|² = 1 + |g¹(τ)|²`

for every delay `τ`. -/
theorem g2_eq_one_add_norm_sq_g1 (F : CircularGaussianField Ω) (τ : ℝ) :
    F.g2 τ = 1 + ‖F.g1 τ‖ ^ 2 := by
  have hI : F.meanIntensity ≠ 0 := ne_of_gt F.meanIntensityAt_zero_pos
  have hK : F.intensityCorrelation 0 τ
      = F.meanIntensity * F.meanIntensity + ‖F.fieldCorrelation 0 τ‖ ^ 2 :=
    intensityCorrelation_eq_meanIntensity F 0 τ
  have hnorm : ‖F.g1 τ‖ ^ 2 = ‖F.fieldCorrelation 0 τ‖ ^ 2 / F.meanIntensity ^ 2 := by
    unfold EnsembleField.g1
    rw [norm_div, div_pow]
    have hIpos : 0 < F.meanIntensity := F.meanIntensityAt_zero_pos
    have hnormI : ‖(F.meanIntensity : ℂ)‖ = F.meanIntensity := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hIpos)]
    rw [hnormI]
  unfold EnsembleField.g2
  rw [hK, hnorm]
  field_simp [hI]

/-- Stationarity makes `g¹` independent of the reference time:
`⟨E*(t)E(t+τ)⟩/⟨I⟩ = g¹(τ)`. -/
theorem g1_time_independent (F : CircularGaussianField Ω) (t τ : ℝ) :
    F.g1At t τ = F.g1 τ := by
  unfold EnsembleField.g1At EnsembleField.g1
  have hs := F.fieldCorrelation_stationary t 0 τ
  simp only [zero_add, add_comm τ t] at hs
  rw [hs]

/-- Stationarity makes `g²` independent of the reference time:
`⟨I(t)I(t+τ)⟩/⟨I⟩² = g²(τ)`. -/
theorem g2_time_independent (F : CircularGaussianField Ω) (t τ : ℝ) :
    F.g2At t τ = F.g2 τ := by
  unfold EnsembleField.g2At EnsembleField.g2
  have hs := intensityCorrelation_stationary F t 0 τ
  simp only [zero_add, add_comm τ t] at hs
  rw [hs]

/-- Full coherence at zero delay: `g¹(0) = 1`. -/
theorem g1_zero_delay (F : CircularGaussianField Ω) : F.g1 0 = 1 := by
  have hI : (F.meanIntensity : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt F.meanIntensityAt_zero_pos)
  unfold EnsembleField.g1
  have hC : F.fieldCorrelation 0 0 = (F.meanIntensity : ℂ) := fieldCorrelation_self F 0
  rw [hC, div_self hI]

/-- The chaotic-light value at zero delay: `g²(0) = 2`. -/
theorem g2_zero_delay_eq_two (F : CircularGaussianField Ω) : F.g2 0 = 2 := by
  rw [g2_eq_one_add_norm_sq_g1, g1_zero_delay]
  simp
  norm_num

/-- Normalized field correlation is bounded by one: `|g¹(τ)| ≤ 1`. -/
theorem norm_g1_le_one (F : CircularGaussianField Ω) (τ : ℝ) : ‖F.g1 τ‖ ≤ 1 := by
  have hI : 0 < F.meanIntensity := F.meanIntensityAt_zero_pos
  have hCS : ‖F.fieldCorrelation 0 τ‖ ^ 2 ≤ F.meanIntensity ^ 2 := by
    have h := norm_sq_fieldCorrelation_le F 0 τ
    rw [meanIntensityAt_stationary, meanIntensityAt_stationary] at h
    simpa [sq] using h
  have hsq : ‖F.fieldCorrelation 0 τ‖ ≤ F.meanIntensity :=
    (sq_le_sq₀ (norm_nonneg (F.fieldCorrelation 0 τ)) (le_of_lt hI)).mp hCS
  unfold EnsembleField.g1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hI)]
  exact (div_le_one hI).mpr hsq

/-- The Siegert relation bounds the intensity correlation: `1 ≤ g²(τ) ≤ 2`. -/
theorem g2_bounds (F : CircularGaussianField Ω) (τ : ℝ) : 1 ≤ F.g2 τ ∧ F.g2 τ ≤ 2 := by
  have h := g2_eq_one_add_norm_sq_g1 F τ
  have hlow : 1 ≤ F.g2 τ := by
    rw [h]
    linarith [sq_nonneg ‖F.g1 τ‖]
  have hhigh : F.g2 τ ≤ 2 := by
    rw [h]
    have hsq : ‖F.g1 τ‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (F.g1 τ), norm_g1_le_one F τ]
    linarith
  exact ⟨hlow, hhigh⟩

/-- **Baseline and coherence factors are not free parameters of the ideal theorem.**
If the experimental form `g²(τ) = B + β·|g¹(τ)|²` holds for every delay and `|g¹|²` is not
constant, then the ideal Siegert relation forces `B = 1` and `β = 1`. -/
theorem ideal_baseline_coherence_forced (F : CircularGaussianField Ω) (B β : ℝ)
    (hfit : ∀ τ : ℝ, F.g2 τ = B + β * ‖F.g1 τ‖ ^ 2)
    {τ₁ τ₂ : ℝ} (hne : ‖F.g1 τ₁‖ ^ 2 ≠ ‖F.g1 τ₂‖ ^ 2) : B = 1 ∧ β = 1 := by
  have h1 := hfit τ₁
  have h2 := hfit τ₂
  rw [g2_eq_one_add_norm_sq_g1] at h1 h2
  have hsub : ‖F.g1 τ₁‖ ^ 2 - ‖F.g1 τ₂‖ ^ 2
      = β * ‖F.g1 τ₁‖ ^ 2 - β * ‖F.g1 τ₂‖ ^ 2 := by linarith
  have hmul : (β - 1) * (‖F.g1 τ₁‖ ^ 2 - ‖F.g1 τ₂‖ ^ 2) = 0 := by
    calc (β - 1) * (‖F.g1 τ₁‖ ^ 2 - ‖F.g1 τ₂‖ ^ 2)
        = β * ‖F.g1 τ₁‖ ^ 2 - β * ‖F.g1 τ₂‖ ^ 2 - (‖F.g1 τ₁‖ ^ 2 - ‖F.g1 τ₂‖ ^ 2) := by ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hβ | hx
  · have hβ1 : β = 1 := by linarith
    rw [hβ1, one_mul] at h1
    exact ⟨by linarith, hβ1⟩
  · exact False.elim (hne (sub_eq_zero.mp hx))

/-- **Unpacking / instantiation theorem.** The Siegert relation holds for any raw data
`(avg, field)` satisfying the listed moment properties; no hypothesis is hidden in the
`Siegert.CircularGaussianField` packaging. -/
theorem siegert_of_moment_data {Ω : Type*} (avg : (Ω → ℂ) → ℂ) (field : ℝ → Ω → ℂ)
    (hadd : ∀ X Y : Ω → ℂ, avg (fun ω => X ω + Y ω) = avg X + avg Y)
    (hsmul : ∀ (c : ℂ) (X : Ω → ℂ), avg (fun ω => c * X ω) = c * avg X)
    (hconj : ∀ X : Ω → ℂ, avg (fun ω => star (X ω)) = star (avg X))
    (hnonneg : ∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ (avg (fun ω => ((X ω : ℝ) : ℂ))).re)
    (hmean : ∀ t : ℝ, avg (field t) = 0)
    (hcirc : ∀ t t' : ℝ, rawPseudoCorrelation avg field t t' = 0)
    (hstat : ∀ s t t' : ℝ,
      rawCorrelation avg field (t + s) (t' + s) = rawCorrelation avg field t t')
    (hwick : ∀ t₁ t₂ t₃ t₄ : ℝ,
      avg (fun ω => star (field t₁ ω) * field t₂ ω * (star (field t₃ ω) * field t₄ ω))
        = rawCorrelation avg field t₁ t₂ * rawCorrelation avg field t₃ t₄
          + rawCorrelation avg field t₁ t₄ * rawCorrelation avg field t₃ t₂)
    (hIpos : 0 < (avg (fun ω => ((rawIntensity field 0 ω : ℝ) : ℂ))).re)
    (τ : ℝ) :
    (EnsembleField.mk avg field).g2 τ = 1 + ‖(EnsembleField.mk avg field).g1 τ‖ ^ 2 :=
  g2_eq_one_add_norm_sq_g1
    (CircularGaussianField.mk ⟨avg, field⟩ hadd hsmul hconj hnonneg hmean hcirc hstat hwick
      hIpos) τ

end Main

/-! ### Necessity of the hypotheses -/

/-- The Siegert relation fails for the circular, stationary, zero-mean but **non-Gaussian**
four-phase field: `g²(0) = 1` while `1 + |g¹(0)|² = 2`. -/
theorem phaseField_siegert_fails :
    ∃ τ : ℝ, phaseField.g2 τ ≠ 1 + ‖phaseField.g1 τ‖ ^ 2 := by
  refine ⟨0, ?_⟩
  have hI : phaseField.meanIntensity = 1 := phaseField_meanIntensity 0
  have hg1 : phaseField.g1 0 = 1 := by
    unfold EnsembleField.g1
    rw [phaseField_fieldCorrelation, hI]
    simp
  have hg2 : phaseField.g2 0 = 1 := by
    unfold EnsembleField.g2
    rw [phaseField_intensityCorrelation, hI]
    norm_num
  rw [hg1, hg2]
  norm_num

/-- The Siegert relation fails for the stationary, zero-mean but **non-circular** two-phase
field. -/
theorem signField_siegert_fails :
    ∃ τ : ℝ, signField.g2 τ ≠ 1 + ‖signField.g1 τ‖ ^ 2 := by
  refine ⟨0, ?_⟩
  have hI : signField.meanIntensity = 1 := signField_meanIntensity 0
  have hg1 : signField.g1 0 = 1 := by
    unfold EnsembleField.g1
    rw [signField_fieldCorrelation, hI]
    simp
  have hg2 : signField.g2 0 = 1 := by
    unfold EnsembleField.g2
    rw [signField_intensityCorrelation, hI]
    norm_num
  rw [hg1, hg2]
  norm_num

/-- The two-point correlation of the drifting toy field is `(1+t)(1+t')`. -/
theorem driftField_fieldCorrelation (t t' : ℝ) :
    driftField.fieldCorrelation t t' = (((1 + t) * (1 + t') : ℝ) : ℂ) := by
  simp [driftField, EnsembleField.fieldCorrelation, rawCorrelation]
  ring

/-- The mean intensity of the drifting toy field is `(1+t)²`. -/
theorem driftField_meanIntensity (t : ℝ) :
    driftField.meanIntensityAt t = (1 + t) ^ 2 := by
  simp [driftField, EnsembleField.meanIntensityAt, EnsembleField.intensity, rawIntensity]
  have h1 : Complex.normSq (1 + (t : ℂ)) = (1 + t) * (1 + t) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]
  have h2 : Complex.normSq (-(t : ℂ) + -1) = (1 + t) * (1 + t) := by
    have h : (-(t : ℂ) + -1) = ((-(1 + t) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.normSq_ofReal]
    ring
  rw [h1, h2]
  ring

/-- The intensity correlation of the drifting toy field is `(1+t)²(1+t')²`. -/
theorem driftField_intensityCorrelation (t t' : ℝ) :
    driftField.intensityCorrelation t t' = (1 + t) ^ 2 * (1 + t') ^ 2 := by
  simp [driftField, EnsembleField.intensityCorrelation, EnsembleField.intensity, rawIntensity]
  have h1 : Complex.normSq (1 + (t : ℂ)) = (1 + t) * (1 + t) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]
  have h2 : Complex.normSq (-(t : ℂ) + -1) = (1 + t) * (1 + t) := by
    have h : (-(t : ℂ) + -1) = ((-(1 + t) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.normSq_ofReal]
    ring
  have h3 : Complex.normSq (1 + (t' : ℂ)) = (1 + t') * (1 + t') := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]
  have h4 : Complex.normSq (-(t' : ℂ) + -1) = (1 + t') * (1 + t') := by
    have h : (-(t' : ℂ) + -1) = ((-(1 + t') : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.normSq_ofReal]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- The Siegert relation fails for the zero-mean but **non-stationary** drifting field. -/
theorem driftField_siegert_fails :
    ∃ τ : ℝ, driftField.g2 τ ≠ 1 + ‖driftField.g1 τ‖ ^ 2 := by
  refine ⟨0, ?_⟩
  have hI : driftField.meanIntensity = 1 := by
    have h := driftField_meanIntensity 0
    norm_num at h
    exact h
  have hg1 : driftField.g1 0 = 1 := by
    unfold EnsembleField.g1
    rw [driftField_fieldCorrelation, hI]
    simp
  have hg2 : driftField.g2 0 = 1 := by
    unfold EnsembleField.g2
    rw [driftField_intensityCorrelation, hI]
    norm_num
  rw [hg1, hg2]
  norm_num

end Siegert
