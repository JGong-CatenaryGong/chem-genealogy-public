/-
  Proofs for the conditional composition between TH-000071 (EDEN) and
  TH-000209 (FOCK) under the explicit bridge of `Definitions.lean`.

  The bridge identifies each occupied right-hand fermionic mode with an
  orthonormal spatial orbital and sends the occupation state to the
  corresponding normalized Slater determinant.  Under this bridge we prove
  that the left-hand electron density is the sum of the squared occupied
  orbitals, that its total integral is the right-hand occupation count, and
  that the accepted left-hand density mass theorem and the accepted right-hand
  total-number eigenvalue theorem instantiate on the same object.

  本文件给出 TH-000071（EDEN）与 TH-000209（FOCK）在 `Definitions.lean`
  显式桥下的条件组合证明。桥把右侧每个被占费米子模式对应到一个正交归一的
  空间轨道，并把占据态送到相应的归一化 Slater 行列式。在该桥下证明：左侧
  电子密度等于被占轨道模平方之和，其全积分等于右侧占据数，且左侧已接受的
  密度质量定理与右侧已接受的总粒子数本征值定理在同一对象上实例化。
-/
import Definitions
import Mathlib.Analysis.Matrix.MeasurableSpace

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ChemRelation

/-- The relative scaling factor has squared modulus `1 / N!`. -/
lemma normSq_slaterScale (N : ℕ) :
    Complex.normSq (slaterScale N) = (1 : ℝ) / (Nat.factorial N : ℝ) := by
  unfold slaterScale
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [one_div]

/-- **Main bridge identity.**  For every orthonormal orbital realization of
    the right-hand modes and every occupation pattern with `m + 1` occupied
    modes, the left-hand electron density of the normalized Slater determinant
    is exactly the sum of squared moduli of the occupied orbitals.

    主桥恒等式：对右侧模式的每个正交归一轨道实现，以及每个占据数为 `m+1`
    的占据模式，归一化 Slater 行列式的左侧电子密度恰等于被占轨道模平方之和。 -/
lemma density_eq_sum_occupied
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) (x : X) :
    EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
      (slaterWave B.orbital n h) x =
      ∑ j : Fin (m + 1),
        Complex.normSq (selectedOrbital B.orbital n h j x) := by
  let φs : Fin (m + 1) → X → ℂ := selectedOrbital B.orbital n h
  have hint : ∀ i j : Fin (m + 1),
      Integrable (fun x => conj (φs i x) * φs j x) μ :=
    selectedOrbital_integrable B n h
  have hov : ∀ i j : Fin (m + 1),
      (∫ x, conj (φs i x) * φs j x ∂μ) =
        if i = j then (1 : ℂ) else 0 :=
    selectedOrbital_orthonormal B n h
  have hleft := EDEN.slater_density_from_orbitals (n := m) (Y := X) μ φs hint hov x
  have hfacne : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by positivity
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hscaled : Complex.normSq (slaterScale (m + 1)) =
      (1 : ℝ) / (Nat.factorial (m + 1) : ℝ) := normSq_slaterScale (m + 1)
  have hnorm (y : Fin m → X) :
      Complex.normSq (slaterWave B.orbital n h (x, y)) =
        Complex.normSq (slaterScale (m + 1)) *
          Complex.normSq (EDEN.orbitalMatrix φs x y).det := by
    unfold slaterWave
    rw [Complex.normSq_mul]
    rfl
  have hdens :
      EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
          (slaterWave B.orbital n h) x =
        ((m + 1 : ℕ) : ℝ) *
          ∫ y : Fin m → X,
            Complex.normSq (slaterWave B.orbital n h (x, y))
              ∂Measure.pi (fun _ : Fin m => μ) := by
    unfold EDEN.electronDensity
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [Complex.normSq_eq_norm_sq]
  rw [hdens]
  simp_rw [hnorm]
  rw [integral_const_mul]
  -- Use the accepted left theorem:
  -- `N * ∫ |det|² / N! = ∑ |φᵢ|²`.
  have hmul : ((m + 1 : ℕ) : ℝ) *
      (∫ y : Fin m → X,
        Complex.normSq (EDEN.orbitalMatrix φs x y).det
          ∂Measure.pi (fun _ : Fin m => μ)) =
      (Nat.factorial (m + 1) : ℝ) *
        ∑ j : Fin (m + 1), Complex.normSq (φs j x) := by
    have h' := congrArg (fun r : ℝ => r * (Nat.factorial (m + 1) : ℝ)) hleft
    field_simp [hfacne] at h'
    simpa [mul_assoc, mul_comm, mul_left_comm] using h'
  rw [show ((m + 1 : ℕ) : ℝ) *
        (Complex.normSq (slaterScale (m + 1)) *
          ∫ y : Fin m → X,
            Complex.normSq (EDEN.orbitalMatrix φs x y).det
              ∂Measure.pi (fun _ : Fin m => μ)) =
        Complex.normSq (slaterScale (m + 1)) *
          (((m + 1 : ℕ) : ℝ) *
            ∫ y : Fin m → X,
              Complex.normSq (EDEN.orbitalMatrix φs x y).det
                ∂Measure.pi (fun _ : Fin m => μ)) by ring]
  rw [hmul, hscaled]
  change (1 / (Nat.factorial (m + 1) : ℝ)) *
      ((Nat.factorial (m + 1) : ℝ) * ∑ j, Complex.normSq (φs j x)) =
    ∑ j, Complex.normSq (φs j x)
  field_simp [hfacne]


/-- Measurability of the orbital matrix along the product coordinates. -/
lemma measurable_orbitalMatrix
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    Measurable (fun z : X × (Fin m → X) =>
      EDEN.orbitalMatrix (selectedOrbital B.orbital n h) z.1 z.2) := by
  classical
  have hφ (i : Fin (m + 1)) : Measurable (fun z : X × (Fin m → X) =>
      selectedOrbital B.orbital n h i z.1) :=
    (selectedOrbital_measurable B n h i).comp measurable_fst
  apply Measurable.of_eval_matrix
  intro r i
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ r
  · simpa [EDEN.orbitalMatrix] using hφ i
  · simpa [EDEN.orbitalMatrix, Function.comp_def] using
      (selectedOrbital_measurable B n h i).comp
        ((measurable_pi_apply k).comp measurable_snd)

/-- Measurability of the Slater determinant along the product coordinates. -/
lemma measurable_slaterDet
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    Measurable (fun z : X × (Fin m → X) =>
      (EDEN.orbitalMatrix (selectedOrbital B.orbital n h) z.1 z.2).det) := by
  have hmat := measurable_orbitalMatrix (K := K) (X := X) (μ := μ) B n h
  have hcont : Continuous (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => A.det) :=
    continuous_id.matrix_det
  exact hcont.measurable.comp hmat

/-- Measurability of the normalized Slater wavefunction on the product. -/
lemma measurable_slaterWave
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    AEStronglyMeasurable (slaterWave B.orbital n h)
      (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
  have hdet := measurable_slaterDet (K := K) (X := X) (μ := μ) B n h
  have hscale : Measurable (fun z : X × (Fin m → X) =>
      slaterScale (m + 1) *
        (EDEN.orbitalMatrix (selectedOrbital B.orbital n h) z.1 z.2).det) :=
    hdet.const_mul (slaterScale (m + 1))
  have hfun : (fun z : X × (Fin m → X) =>
      slaterScale (m + 1) *
        (EDEN.orbitalMatrix (selectedOrbital B.orbital n h) z.1 z.2).det) =
      slaterWave B.orbital n h := by
    funext z
    unfold slaterWave
    rfl
  rw [← hfun]
  exact hscale.aestronglyMeasurable


/-- Integrability of the squared modulus of a finite linear combination of
    functions whose pairwise overlap products are integrable. -/
lemma integrable_normSq_sum {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {μ : Measure Y} (a : ι → ℂ) (c : ι → Y → ℂ)
    (hint : ∀ i j, Integrable (fun y => conj (c i y) * c j y) μ) :
    Integrable (fun y => Complex.normSq (∑ i, a i * c i y)) μ := by
  classical
  let term (i j : ι) (y : Y) : ℂ := (conj (a i) * a j) * (conj (c i y) * c j y)
  have hterm (i j : ι) : Integrable (term i j) μ := (hint i j).const_mul _
  have hsum : Integrable (fun y => ∑ i, ∑ j, term i j y) μ :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hterm i j
  have hexp (y : Y) :
      (Complex.normSq (∑ i, a i * c i y) : ℂ) =
        ∑ i, ∑ j, term i j y := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcomplex : Integrable (fun y => (Complex.normSq (∑ i, a i * c i y) : ℂ)) μ := by
    rw [show (fun y => (Complex.normSq (∑ i, a i * c i y) : ℂ)) =
      fun y => ∑ i, ∑ j, term i j y from funext hexp]
    exact hsum
  simpa using hcomplex.re

/-- The squared determinant is integrable as a function of the remaining
    `m` particle coordinates, for each fixed value of the first coordinate. -/
lemma integrable_det_normSq
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1)
    (x : X) :
    Integrable (fun y : Fin m → X =>
        Complex.normSq
          (EDEN.orbitalMatrix (selectedOrbital B.orbital n h) x y).det)
      (Measure.pi (fun _ : Fin m => μ)) := by
  classical
  let φs : Fin (m + 1) → X → ℂ := selectedOrbital B.orbital n h
  let A : (Fin m → X) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun y => EDEN.orbitalMatrix φs x y
  have hcof : ∀ i j : Fin (m + 1),
      Integrable
        (fun y : Fin m → X =>
          conj (EDEN.signedMinor (A y) i) * EDEN.signedMinor (A y) j)
        (Measure.pi (fun _ : Fin m => μ)) := by
    intro i j
    simpa [A] using
      (EDEN.slater_cofactor_gram (n := m) (Y := X) μ φs
        (selectedOrbital_integrable B n h)
        (selectedOrbital_orthonormal B n h) x i j).1
  have hfun : (fun y : Fin m → X => Complex.normSq (A y).det) =
      fun y => Complex.normSq
        (∑ i : Fin (m + 1), φs i x * EDEN.signedMinor (A y) i) := by
    funext y
    rw [EDEN.slater_laplace]
    congr 1
  rw [hfun]
  exact integrable_normSq_sum (fun i => φs i x)
    (fun i y => EDEN.signedMinor (A y) i) hcof


/-- Integrability of the squared modulus of each selected orbital. -/
lemma integrable_normSq_selected
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1)
    (i : Fin (m + 1)) :
    Integrable (fun x => Complex.normSq (selectedOrbital B.orbital n h i x)) μ := by
  have hcomplex : Integrable
      (fun x => (Complex.normSq (selectedOrbital B.orbital n h i x) : ℂ)) μ := by
    have h := selectedOrbital_integrable B n h i i
    simpa [Complex.normSq_eq_conj_mul_self] using h
  simpa using hcomplex.re

/-- Each selected orbital has unit squared norm. -/
lemma integral_normSq_selected_eq_one
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1)
    (i : Fin (m + 1)) :
    (∫ x, Complex.normSq (selectedOrbital B.orbital n h i x) ∂μ) = 1 := by
  have hcomplex_int : Integrable
      (fun x => (Complex.normSq (selectedOrbital B.orbital n h i x) : ℂ)) μ := by
    have h := selectedOrbital_integrable B n h i i
    simpa [Complex.normSq_eq_conj_mul_self] using h
  have hcomplex : (∫ x, (Complex.normSq (selectedOrbital B.orbital n h i x) : ℂ) ∂μ) =
      (1 : ℂ) := by
    calc
      (∫ x, (Complex.normSq (selectedOrbital B.orbital n h i x) : ℂ) ∂μ)
          = ∫ x, conj (selectedOrbital B.orbital n h i x) *
              selectedOrbital B.orbital n h i x ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            exact Complex.normSq_eq_conj_mul_self
      _ = 1 := by
            simpa using selectedOrbital_orthonormal B n h i i
  have hre := integral_re hcomplex_int
  rw [hcomplex] at hre
  simpa using hre

/-- The integral of the Slater electron density is the occupation count. -/
lemma integral_density_eq_occCount
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    (∫ x, EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
        (slaterWave B.orbital n h) x ∂μ) = (occCount n : ℝ) := by
  have hdensity : (fun x => EDEN.electronDensity (m + 1)
        (Measure.pi (fun _ : Fin m => μ)) (slaterWave B.orbital n h) x) =
      fun x => ∑ j : Fin (m + 1),
        Complex.normSq (selectedOrbital B.orbital n h j x) := by
    funext x
    exact density_eq_sum_occupied B n h x
  rw [hdensity]
  rw [integral_finsetSum _ (fun j _ => integrable_normSq_selected B n h j)]
  simp_rw [integral_normSq_selected_eq_one B n h]
  simp [h]

/-- The marginal norm integral of the normalized Slater determinant at a fixed
    first coordinate. -/
lemma integral_y_slaterWave_sq
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1)
    (x : X) :
    (∫ y : Fin m → X, ‖slaterWave B.orbital n h (x, y)‖ ^ 2
        ∂Measure.pi (fun _ : Fin m => μ)) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (m + 1),
          Complex.normSq (selectedOrbital B.orbital n h j x) := by
  have hdens := density_eq_sum_occupied B n h x
  unfold EDEN.electronDensity at hdens
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    (∫ y : Fin m → X, ‖slaterWave B.orbital n h (x, y)‖ ^ 2
        ∂Measure.pi (fun _ : Fin m => μ))
        = (((m + 1 : ℕ) : ℝ) *
            ∫ y : Fin m → X, ‖slaterWave B.orbital n h (x, y)‖ ^ 2
              ∂Measure.pi (fun _ : Fin m => μ)) / ((m + 1 : ℕ) : ℝ) := by
          field_simp [hN]
    _ = (∑ j : Fin (m + 1),
          Complex.normSq (selectedOrbital B.orbital n h j x)) /
            ((m + 1 : ℕ) : ℝ) := by
          rw [hdens]
    _ = (1 / ((m + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (m + 1),
            Complex.normSq (selectedOrbital B.orbital n h j x) := by ring

/-- The squared normalized Slater wavefunction is integrable on the product
    space. -/
lemma integrable_slaterWave_sq
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    Integrable (fun z : X × (Fin m → X) => ‖slaterWave B.orbital n h z‖ ^ 2)
      (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
  have hmeas : AEStronglyMeasurable
      (fun z : X × (Fin m → X) => ‖slaterWave B.orbital n h z‖ ^ 2)
      (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
    (measurable_slaterWave B n h).norm.pow 2
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with x
    have hdet := integrable_det_normSq B n h x
    have hfun : (fun y : Fin m → X => ‖slaterWave B.orbital n h (x, y)‖ ^ 2) =
        fun y => Complex.normSq (slaterScale (m + 1)) *
          Complex.normSq
            (EDEN.orbitalMatrix (selectedOrbital B.orbital n h) x y).det := by
      funext y
      rw [← Complex.normSq_eq_norm_sq]
      unfold slaterWave
      rw [Complex.normSq_mul]
      rfl
    rw [hfun]
    exact hdet.const_mul _
  · have hinner : (fun x : X => ∫ y : Fin m → X,
        ‖‖slaterWave B.orbital n h (x, y)‖ ^ 2‖
          ∂Measure.pi (fun _ : Fin m => μ)) =
        fun x => (1 / ((m + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (m + 1),
            Complex.normSq (selectedOrbital B.orbital n h j x) := by
      funext x
      have hnonneg : (fun y : Fin m → X =>
          ‖‖slaterWave B.orbital n h (x, y)‖ ^ 2‖) =
          fun y => ‖slaterWave B.orbital n h (x, y)‖ ^ 2 := by
        funext y
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnonneg]
      exact integral_y_slaterWave_sq B n h x
    rw [hinner]
    exact (integrable_finsetSum _
      (fun j _ => integrable_normSq_selected B n h j)).const_mul _

/-- The normalized Slater determinant has unit `L²` norm on the product. -/
lemma slaterWave_norm_eq_one
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    (∫ z : X × (Fin m → X), ‖slaterWave B.orbital n h z‖ ^ 2
      ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) = 1 := by
  have hint := integrable_slaterWave_sq B n h
  rw [integral_prod _ hint]
  simp_rw [integral_y_slaterWave_sq B n h]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun j _ => integrable_normSq_selected B n h j)]
  simp_rw [integral_normSq_selected_eq_one B n h]
  simp
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN]


/-- The accepted left-hand electron-density mass theorem instantiates on the
    normalized Slater determinant constructed from the bridge. -/
lemma electronDensity_mass_slater
    {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K) (h : occCount n = m + 1) :
    (∫ x, EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
        (slaterWave B.orbital n h) x ∂μ) = ((m + 1 : ℕ) : ℝ) := by
  exact EDEN.electronDensity_mass (m + 1) μ
    (Measure.pi (fun _ : Fin m => μ)) (slaterWave B.orbital n h)
    (integrable_slaterWave_sq B n h) (slaterWave_norm_eq_one B n h)

/-- The accepted right-hand total-number eigenvalue, rewritten with the
    bridge occupation count. -/
lemma totalNum_eq_occCountBasis {K : ℕ} (n : FOCK.Occ K) :
    FOCK.totalNum (FOCK.fockBasis n) = (occCount n : ℝ) • FOCK.fockBasis n := by
  rw [FOCK.totalNum_basis, ← occCount_eq_sum n]

end ChemRelation
