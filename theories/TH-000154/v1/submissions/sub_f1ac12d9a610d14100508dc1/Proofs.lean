import Statements

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal ComplexInnerProductSpace

namespace Born

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Probabilities of regions -/

theorem probability_univ (Ψ : Wavefunction X μ) : probability Ψ Set.univ = 1 := by
  rw [probability, setIntegral_univ]
  exact Ψ.normalized

theorem probability_nonneg (Ψ : Wavefunction X μ) (s : Set X) : 0 ≤ probability Ψ s :=
  integral_nonneg fun x => sq_nonneg (‖Ψ x‖)

theorem probability_le_one (Ψ : Wavefunction X μ) (s : Set X) : probability Ψ s ≤ 1 := by
  have h := setIntegral_le_integral (s := s) Ψ.integrable_normSq
    (ae_of_all _ fun x => sq_nonneg (‖Ψ x‖))
  rw [probability, ← Ψ.normalized]
  exact h

theorem probability_add_compl (Ψ : Wavefunction X μ) {s : Set X} (hs : MeasurableSet s) :
    probability Ψ s + probability Ψ sᶜ = 1 := by
  rw [probability, probability, integral_add_compl hs Ψ.integrable_normSq, Ψ.normalized]

theorem probability_union (Ψ : Wavefunction X μ) {s t : Set X} (hst : Disjoint s t)
    (ht : MeasurableSet t) :
    probability Ψ (s ∪ t) = probability Ψ s + probability Ψ t := by
  rw [probability, probability, probability,
    setIntegral_union hst ht Ψ.integrable_normSq.integrableOn Ψ.integrable_normSq.integrableOn]

theorem probability_mono (Ψ : Wavefunction X μ) {s t : Set X} (hst : s ⊆ t) :
    probability Ψ s ≤ probability Ψ t :=
  setIntegral_mono_set Ψ.integrable_normSq.integrableOn
    (ae_of_all _ fun x => sq_nonneg (‖Ψ x‖)) (ae_of_all _ fun _ hx => hst hx)

/-! ### The Born density induces a probability measure -/

theorem lintegral_densityENN_eq_one (Ψ : Wavefunction X μ) :
    ∫⁻ x, densityENN Ψ x ∂μ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal Ψ.integrable_normSq
    (ae_of_all _ fun x => sq_nonneg (‖Ψ x‖))
  rw [Ψ.normalized] at h
  simp only [densityENN]
  rw [← h]
  simp

theorem withDensity_univ_eq_one (Ψ : Wavefunction X μ) :
    μ.withDensity (densityENN Ψ) Set.univ = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_densityENN_eq_one Ψ

theorem isProbabilityMeasure_withDensity (Ψ : Wavefunction X μ) :
    IsProbabilityMeasure (μ.withDensity (densityENN Ψ)) :=
  ⟨withDensity_univ_eq_one Ψ⟩

theorem withDensity_apply_eq_probability (Ψ : Wavefunction X μ) {s : Set X}
    (hs : MeasurableSet s) :
    μ.withDensity (densityENN Ψ) s = ENNReal.ofReal (probability Ψ s) := by
  rw [withDensity_apply _ hs, probability]
  exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s)
    Ψ.integrable_normSq.integrableOn (ae_of_all _ fun x => sq_nonneg (‖Ψ x‖))).symm

/-! ### The bundled probabilistic statement -/

/-- The Born density, read as a real-valued density, integrates to one. -/
theorem density_integral_eq_one (Ψ : Wavefunction X μ) :
    ∫ x, ((density Ψ x : ℝ≥0) : ℝ) ∂μ = 1 := by
  simp only [density_coe]
  exact Ψ.normalized

theorem born_normalization (Ψ : Wavefunction X μ) : NormalizationStatement Ψ :=
  ⟨probability_univ Ψ, lintegral_densityENN_eq_one Ψ, density_integral_eq_one Ψ,
    probability_nonneg Ψ, probability_le_one Ψ⟩

theorem born_additivity (Ψ : Wavefunction X μ) : AdditivityStatement Ψ :=
  ⟨fun _ hs => probability_add_compl Ψ hs,
    fun _ _ hst ht => probability_union Ψ hst ht,
    fun _ _ hst => probability_mono Ψ hst⟩

theorem born_density_measure (Ψ : Wavefunction X μ) : DensityMeasureStatement Ψ :=
  ⟨isProbabilityMeasure_withDensity Ψ, fun _ hs => withDensity_apply_eq_probability Ψ hs⟩

theorem born_main (Ψ : Wavefunction X μ) : MainStatement Ψ :=
  ⟨born_normalization Ψ, born_additivity Ψ, born_density_measure Ψ⟩

/-! ### Expectation values of Hermitian observables -/

section Observable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The expectation value of a Hermitian observable is invariant under complex
conjugation. -/
theorem expectation_conj_eq_self (A : HermitianOperator E) (ψ : E) :
    star (expectation A ψ) = expectation A ψ := by
  have h1 : ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := A.isHermitian ψ ψ
  have h2 : star (⟪ψ, A ψ⟫) = ⟪A ψ, ψ⟫ := inner_conj_symm (𝕜 := ℂ) (x := A ψ) (y := ψ)
  rw [expectation, h2, h1]

/-- The expectation value of a Hermitian observable is real. -/
theorem expectation_im_eq_zero (A : HermitianOperator E) (ψ : E) :
    (expectation A ψ).im = 0 :=
  Complex.conj_eq_iff_im.mp (expectation_conj_eq_self A ψ)

/-- A real expectation value equals the embedding of its own real part. -/
theorem expectation_eq_re (A : HermitianOperator E) (ψ : E) :
    expectation A ψ = ((expectation A ψ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [expectation_im_eq_zero A ψ]

/-- Expectation values are quadratic in the state: rescaling the state by `c`
rescales the expectation by `‖c‖²`. -/
theorem expectation_smul (A : HermitianOperator E) (c : ℂ) (ψ : E) :
    expectation A (c • ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * expectation A ψ := by
  have hc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [starRingEnd_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [expectation, expectation, A.map_smul, inner_smul_left, inner_smul_right, ← hc,
    mul_assoc]

theorem born_expectation : ExpectationStatement := by
  intro E _ _ A ψ
  exact ⟨expectation_im_eq_zero A ψ, expectation_eq_re A ψ⟩

end Observable

/-! ### Expansion in an orthonormal basis -/

section Expansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (b : HilbertBasis ι ℂ E)

/-- Scalar identity underlying the reality of squared moduli. -/
theorem coe_mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- Termwise identity behind Parseval's identity: `⟪Ψ,ψ_i⟫ ⟪ψ_i,Ψ⟫ = |c_i|²`. -/
theorem inner_mul_inner_eq_coefficient (Ψ : E) (i : ι) :
    ⟪Ψ, b i⟫ * ⟪b i, Ψ⟫ = ((‖coefficient b Ψ i‖ ^ 2 : ℝ) : ℂ) := by
  have h : ⟪b i, Ψ⟫ = star (⟪Ψ, b i⟫) := by
    rw [← inner_conj_symm (𝕜 := ℂ) (x := Ψ) (y := b i)]
    simp
  simp only [coefficient, h, norm_star, coe_mul_star_eq]

variable [CompleteSpace E]

/-- Expansion coefficients of a normalized state have squared moduli summing to one. -/
theorem expansion_tsum_eq_one (Ψ : E) (hΨ : ‖Ψ‖ = 1) :
    ∑' i, ‖coefficient b Ψ i‖ ^ 2 = 1 := by
  have hsum : ∑' i, ⟪Ψ, b i⟫ * ⟪b i, Ψ⟫ = ⟪Ψ, Ψ⟫ := b.tsum_inner_mul_inner Ψ Ψ
  have hcomplex : ((∑' i, ‖coefficient b Ψ i‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    calc ∑' i, ((‖coefficient b Ψ i‖ ^ 2 : ℝ) : ℂ)
        = ∑' i, (⟪Ψ, b i⟫ * ⟪b i, Ψ⟫) :=
          tsum_congr fun i => (inner_mul_inner_eq_coefficient b Ψ i).symm
      _ = ⟪Ψ, Ψ⟫ := hsum
      _ = ((1 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hΨ]
          norm_num
  exact Complex.ofReal_injective hcomplex

theorem born_expansion : ExpansionStatement := by
  intro E _ _ _ ι b Ψ hΨ
  exact expansion_tsum_eq_one b Ψ hΨ

end Expansion

/-! ### Unnormalized trial functions -/

theorem mass_wavefunction (Ψ : Wavefunction X μ) : mass (fun x => Ψ x) μ = 1 :=
  Ψ.normalized

/-- Rescaling a trial function by `c` rescales its total mass by `‖c‖²`. -/
theorem mass_smul (f : X → ℂ) (c : ℂ) (μ : Measure X) :
    mass (fun x => c • f x) μ = ‖c‖ ^ 2 * mass f μ := by
  have hpt : ∀ x : X, ‖c • f x‖ ^ 2 = ‖c‖ ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    rw [norm_smul, mul_pow]
  simp only [mass, hpt]
  simpa using integral_const_mul (μ := μ) (‖c‖ ^ 2) (fun x : X => ‖f x‖ ^ 2)

/-- An unnormalized rescaling of a normalized state never has total mass one. -/
theorem mass_smul_ne_one (Ψ : Wavefunction X μ) {c : ℂ} (hc : ‖c‖ ≠ 1) :
    mass (fun x => c • Ψ x) μ ≠ 1 := by
  rw [mass_smul, mass_wavefunction, mul_one]
  intro h
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact hc h1
  · nlinarith [norm_nonneg c]

theorem born_unnormalized : UnnormalizedStatement := by
  intro X _ μ Ψ c
  exact mass_smul (fun x => Ψ x) c μ

/-! ### Nontriviality: an explicitly computed normalized state on `ℝ` -/

/-- Amplitude equal to one on the open unit interval and zero elsewhere. -/
def unitAmp : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))

theorem unitAmp_normSq :
    (fun x : ℝ => ‖unitAmp x‖ ^ 2) = (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · simp [unitAmp, hx]
  · simp [unitAmp, hx]

theorem unitAmp_integrable : Integrable (fun x : ℝ => ‖unitAmp x‖ ^ 2) volume := by
  rw [unitAmp_normSq]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo]))

theorem unitAmp_integral : (∫ x : ℝ, ‖unitAmp x‖ ^ 2 ∂volume) = 1 := by
  rw [unitAmp_normSq, integral_indicator measurableSet_Ioo]
  simp

/-- The indicator of the unit interval, a concrete normalized state on `ℝ`. -/
def unitWave : Wavefunction ℝ volume where
  toFun := unitAmp
  measurable_toFun := measurable_const.indicator measurableSet_Ioo
  squareIntegrable_toFun := unitAmp_integrable
  normalized := unitAmp_integral

/-- Born probability of a subinterval of `(0,1)` equals its length. -/
theorem probability_unitWave_Ioo {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    probability unitWave (Set.Ioo a b) = b - a := by
  have hcongr : ∀ x ∈ Set.Ioo a b, ‖(unitWave : ℝ → ℂ) x‖ ^ 2 = (1 : ℝ) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt h0 hx.1, lt_of_lt_of_le hx.2 h1⟩
    simp [unitWave, unitAmp, hx']
  rw [probability, setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
    smul_eq_mul, mul_one]
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]

theorem unitWave_probability_half :
    probability unitWave (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
  have h := probability_unitWave_Ioo (a := 0) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  rw [h]
  norm_num

theorem unitWave_probability_half_right :
    probability unitWave (Set.Ioo (1 / 2 : ℝ) 1) = 1 / 2 := by
  have h := probability_unitWave_Ioo (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [h]
  norm_num

/-- The theory is non-vacuous: a concrete state whose Born probabilities are computed
exactly, with two disjoint half-intervals each carrying probability `1/2`. -/
theorem nontriviality :
    ∃ Ψ : Wavefunction ℝ volume,
      probability Ψ Set.univ = 1 ∧
      probability Ψ (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 ∧
      probability Ψ (Set.Ioo (1 / 2 : ℝ) 1) = 1 / 2 :=
  ⟨unitWave, probability_univ unitWave, unitWave_probability_half,
    unitWave_probability_half_right⟩

/-! ### Nontriviality: the expectation value depends on the observable -/

/-- The identity observable on `ℂ`. -/
def idObs : HermitianOperator ℂ where
  toFun := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  isHermitian := fun _ _ => rfl

/-- Twice the identity observable on `ℂ`. -/
def twoIdObs : HermitianOperator ℂ where
  toFun := fun z => (2 : ℂ) • z
  map_add := by intro x y; rw [smul_add]
  map_smul := by intro c x; rw [smul_comm]
  isHermitian := by
    intro x y
    have h : (starRingEnd ℂ) (2 : ℂ) = 2 := star_ofNat 2
    rw [inner_smul_left, inner_smul_right, h]

/-- Two distinct Hermitian observables give distinct expectation values on the same
state, so `expectation` is not a constant function of the state alone. -/
theorem distinct_expectations :
    expectation twoIdObs (1 : ℂ) ≠ expectation idObs (1 : ℂ) := by
  have h1 : expectation idObs (1 : ℂ) = 1 := by
    simp [expectation, idObs]
  have h2 : expectation twoIdObs (1 : ℂ) = 2 := by
    simp [expectation, twoIdObs]
  rw [h1, h2]
  norm_num

end Born
