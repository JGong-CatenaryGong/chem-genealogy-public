import Proofs.Gaussian

/-!
# Concrete normalized Gaussian one-electron wavefunction witness (TH-000260)

Constructs a normalized, antisymmetric one-electron wavefunction (`N = n + 1` with `n = 0`)
whose spatial amplitude in spin channel `0` is `C exp(-a ‖r‖²)` and in spin channel `1` is `0`,
with `C` chosen so normalization holds exactly. Proves that its 1-RDM kernel `oneRDM W` equals
`gaussianKernel (C²) a`, so by the Gaussian kernel kinetic-energy theorem its card-form kinetic
energy is a strictly positive real number and its electron density integrates to `N = 1`.
This proves all card hypotheses and conclusions simultaneously on an explicit physical model.
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

section GaussianWavefunction

private lemma integral_tail_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin 0 → Spatial) → E) :
    (∫ z, f z ∂tailSpatialMeasure 0) = f 0 := by
  unfold tailSpatialMeasure
  rw [Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure Spatial)) 0, integral_dirac]

private lemma sum_spinTail_zero {M : Type*} [AddCommMonoid M] (f : (Fin 0 → Spin) → M) :
    (∑ σ : Fin 0 → Spin, f σ) = f 0 := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

private lemma gaussianWavefunction_cons (a C : ℝ) (r : Spatial) (s : Spin)
    (z : Fin 0 → Spatial) (σ : Fin 0 → Spin) :
    gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ) =
      if s = (0 : Spin) then ((C * gaussianOrbital a r : ℝ) : ℂ) else 0 := by
  simp [gaussianWavefunction]

lemma gaussianWavefunction_antisymmetric (a C : ℝ) :
    Antisymmetric (n := 0) (gaussianWavefunction a C) := by
  intro i j hij x τ
  apply absurd _ hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

lemma gaussianOrbital_sq_eq_exp (a : ℝ) (r : Spatial) :
    gaussianOrbital a r ^ 2 = Real.exp (-(2 * a) * ‖r‖ ^ 2) := by
  rw [pow_two, gaussianOrbital_mul_self]

private lemma gaussian_tail_normSq_integral (a C : ℝ) (r : Spatial) (s : Spin) (σ : Fin 0 → Spin) :
    (∫ z : (Fin 0 → Spatial),
      Complex.normSq (gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure 0) =
      (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0) := by
  rw [integral_tail_zero, gaussianWavefunction_cons]
  by_cases hs : s = (0 : Spin)
  · simp [hs, pow_two, Complex.normSq_ofReal]
    ring
  · simp [hs]

private lemma gaussian_tail_integrable_of_channel (a C : ℝ) (ha : 0 < a) (s : Spin) (_σ : Fin 0 → Spin) :
    Integrable (fun r : Spatial => (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0))
      (volume : Measure Spatial) := by
  by_cases hs : s = (0 : Spin)
  · simp only [hs, ite_true]
    have heq : (fun r : Spatial => (C * gaussianOrbital a r) ^ 2) =
        fun r => (C ^ 2) * Real.exp (-(2 * a) * ‖r‖ ^ 2) := by
      funext r
      rw [mul_pow, gaussianOrbital_sq_eq_exp]
    rw [heq]
    exact (integrable_gauss_exp (b := 2 * a) (by linarith)).const_mul (C ^ 2)
  · simp only [hs, ite_false]
    exact integrable_zero _ _ _

lemma gaussianWavefunction_isNormalized_of_sq_integral {a C : ℝ} (ha : 0 < a)
    (hC : C ^ 2 * (∫ r : Spatial, Real.exp (-(2 * a) * ‖r‖ ^ 2) ∂(volume : Measure Spatial)) = 1) :
    IsNormalized (gaussianWavefunction a C) := by
  constructor
  · intro s σ
    have heq : (fun r : Spatial => ∫ z : (Fin 0 → Spatial),
        Complex.normSq (gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure 0)
        = fun r : Spatial => (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0) := by
      funext r
      exact gaussian_tail_normSq_integral a C r s σ
    rw [heq]
    exact gaussian_tail_integrable_of_channel a C ha s σ
  · have hinner : ∀ r : Spatial, (∑ s : Spin, ∑ σ : Fin 0 → Spin,
        ∫ z : (Fin 0 → Spatial),
          Complex.normSq (gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure 0)
        = (C ^ 2) * Real.exp (-(2 * a) * ‖r‖ ^ 2) := by
      intro r
      have h1 : (∑ s : Spin, ∑ σ : Fin 0 → Spin,
          ∫ z : (Fin 0 → Spatial),
            Complex.normSq (gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure 0)
          = ∑ s : Spin, (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        calc (∑ σ : Fin 0 → Spin,
            ∫ z : (Fin 0 → Spatial),
              Complex.normSq (gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure 0)
            = ∑ _σ : Fin 0 → Spin, (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro σ _
              exact gaussian_tail_normSq_integral a C r s σ
          _ = (if s = (0 : Spin) then (C * gaussianOrbital a r) ^ 2 else 0) := sum_spinTail_zero _
      rw [h1, Fin.sum_univ_two]
      simp [mul_pow, gaussianOrbital_sq_eq_exp]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_const_mul]
    exact hC

/-- For arbitrary real amplitude scale `C` and `a`, the spin-summed `gamma1` of the Gaussian
amplitude equals the rank-one Gaussian kernel `gaussianKernel (C²) a`. -/
theorem gaussianAmplitude_gamma1_eq (a C : ℝ) (r r' : Spatial) :
    gamma1 (n := 0) (gaussianWavefunction a C) r r' = gaussianKernel (C ^ 2) a r r' := by
  unfold gamma1 gaussianKernel
  have hterm : ∀ (s : Spin) (z : Fin 0 → Spatial) (σ : Fin 0 → Spin),
      conj (gaussianWavefunction a C (Fin.cons r' z) (Fin.cons s σ)) *
        gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ) =
        (if s = (0 : Spin) then Complex.ofReal (C ^ 2 * gaussianOrbital a r * gaussianOrbital a r')
          else 0) := by
    intro s z σ
    rw [gaussianWavefunction_cons, gaussianWavefunction_cons]
    by_cases hs : s = (0 : Spin)
    · simp only [hs, ite_true, Complex.conj_ofReal, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      ring
    · simp only [hs, ite_false, map_zero, zero_mul]
  have hchan : ∀ s : Spin, (∑ σ : Fin 0 → Spin,
      ∫ z : (Fin 0 → Spatial),
        conj (gaussianWavefunction a C (Fin.cons r' z) (Fin.cons s σ)) *
          gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ) ∂tailSpatialMeasure 0)
      = (if s = (0 : Spin) then Complex.ofReal (C ^ 2 * gaussianOrbital a r * gaussianOrbital a r')
          else 0) := by
    intro s
    calc (∑ σ : Fin 0 → Spin,
        ∫ z : (Fin 0 → Spatial),
          conj (gaussianWavefunction a C (Fin.cons r' z) (Fin.cons s σ)) *
            gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ) ∂tailSpatialMeasure 0)
        = ∑ _σ : Fin 0 → Spin,
            (if s = (0 : Spin) then Complex.ofReal (C ^ 2 * gaussianOrbital a r * gaussianOrbital a r')
              else 0) := by
          apply Finset.sum_congr rfl
          intro σ _
          exact (integral_congr_ae (Filter.Eventually.of_forall (fun z => hterm s z σ))).trans
            (integral_tail_zero _)
      _ = _ := sum_spinTail_zero _
  calc ((0 + 1 : ℕ) : ℂ) * ∑ s : Spin, ∑ σ : Fin 0 → Spin,
        ∫ z : (Fin 0 → Spatial),
          conj (gaussianWavefunction a C (Fin.cons r' z) (Fin.cons s σ)) *
            gaussianWavefunction a C (Fin.cons r z) (Fin.cons s σ) ∂tailSpatialMeasure 0
      = ((0 + 1 : ℕ) : ℂ) * ∑ s : Spin,
          (if s = (0 : Spin) then Complex.ofReal (C ^ 2 * gaussianOrbital a r * gaussianOrbital a r')
            else 0) := by
        apply congrArg (fun S : ℂ => ((0 + 1 : ℕ) : ℂ) * S)
        apply Finset.sum_congr rfl
        intro s _
        exact hchan s
    _ = Complex.ofReal (C ^ 2 * gaussianOrbital a r * gaussianOrbital a r') := by
        rw [Fin.sum_univ_two]
        simp

/-- Existence of a normalized antisymmetric Gaussian wavefunction with positive scale `C`. -/
theorem exists_normalized_gaussianWavefunction {a : ℝ} (ha : 0 < a) :
    ∃ (W : ElectronWavefunction 0) (C : ℝ),
      0 < C ∧ W.amplitude = gaussianWavefunction a C := by
  set I : ℝ := ∫ r : Spatial, Real.exp (-(2 * a) * ‖r‖ ^ 2) ∂(volume : Measure Spatial) with hI_def
  have hIint : Integrable (fun r : Spatial => Real.exp (-(2 * a) * ‖r‖ ^ 2)) (volume : Measure Spatial) :=
    integrable_gauss_exp (b := 2 * a) (by linarith)
  have hIpos : 0 < I := by
    rw [hI_def]
    have hcont : Continuous (fun r : Spatial => Real.exp (-(2 * a) * ‖r‖ ^ 2)) := by fun_prop
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hIint
      (fun r => (Real.exp_pos _).le) (x := (0 : Spatial)) (by simp)
  let C : ℝ := (Real.sqrt I)⁻¹
  have hCpos : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr hIpos)
  have hCsq : C ^ 2 * I = 1 := by
    have h : C ^ 2 = I⁻¹ := by
      dsimp [C]
      rw [inv_pow, Real.sq_sqrt hIpos.le]
    rw [h, inv_mul_cancel₀ (ne_of_gt hIpos)]
  have hC_eq : C ^ 2 * (∫ r : Spatial, Real.exp (-(2 * a) * ‖r‖ ^ 2) ∂(volume : Measure Spatial)) = 1 := by
    rw [← hI_def]
    exact hCsq
  have hnorm := gaussianWavefunction_isNormalized_of_sq_integral ha hC_eq
  have hanti := gaussianWavefunction_antisymmetric a C
  exact ⟨{ amplitude := gaussianWavefunction a C, normalized := hnorm, antisymmetric := hanti },
    C, hCpos, rfl⟩

/-- **Non-vacuity and strict positivity witness on a normalized antisymmetric wavefunction**:
for a concrete `a = 1` parameter there is a normalized, antisymmetric one-electron Gaussian
wavefunction `W` whose card-form kinetic energy `wavefunctionKineticEnergy W` is a strictly
positive real number, and whose electron density integrates to `N = 1`. -/
theorem exists_wavefunction_kineticEnergy_pos_and_electronNumber :
    ∃ (W : ElectronWavefunction 0) (T_real : ℝ),
      0 < T_real ∧
      wavefunctionKineticEnergy W = Complex.ofReal T_real ∧
      (∫ r : Spatial, electronDensity W.amplitude r ∂(volume : Measure Spatial)) = (1 : ℝ) := by
  have ha : (0 : ℝ) < 1 := by norm_num
  obtain ⟨W, C, hCpos, hC_eq⟩ := exists_normalized_gaussianWavefunction ha
  have hCsq_pos : 0 < C ^ 2 := pow_pos hCpos 2
  have hK_eq : oneRDM W = gaussianKernel (C ^ 2) (1 : ℝ) := by
    funext r r'
    unfold oneRDM
    rw [hC_eq]
    exact gaussianAmplitude_gamma1_eq (1 : ℝ) C r r'
  have hKpos := gaussianKernel_kineticEnergy_eq_posDirichlet
    (EuclideanSpace.basisFun (Fin 3) ℝ) (c := C ^ 2) (a := (1 : ℝ)) ha hCsq_pos
  refine ⟨W, (1 / 2 : ℝ) * ∫ r : Spatial,
    (4 * (1 : ℝ) ^ 2 * C ^ 2) * (‖r‖ ^ 2 * Real.exp (-(2 * (1 : ℝ)) * ‖r‖ ^ 2)) ∂(volume : Measure Spatial),
    hKpos.1, ?_, ?_⟩
  · unfold wavefunctionKineticEnergy
    rw [hK_eq]
    exact hKpos.2
  · have htr := integral_electronDensity_eq_electronNumber W
    simpa using htr

end GaussianWavefunction

end TRDM
