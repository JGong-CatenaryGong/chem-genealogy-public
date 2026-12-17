import Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

/-!
# SGM — proofs
-/

namespace SGM

open scoped BigOperators Topology
open Filter

/-! ## `J ≥ 0` and its zero set vs SCF stationarity -/

theorem gradSq_nonneg {K : ℕ} (M : RotationModel K) (κ : Rot K) : 0 ≤ gradSq M κ :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (M.G κ i))

theorem gradSq_eq_zero_iff {K : ℕ} (M : RotationModel K) (κ : Rot K) :
    gradSq M κ = 0 ↔ IsSCF M κ := by
  unfold gradSq IsSCF
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (M.G κ i))]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h]
    simp

theorem scf_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K) (h : IsSCF M κ) :
    gradSq M κ = 0 :=
  (gradSq_eq_zero_iff M κ).mpr h

theorem gradSq_zero_scf {K : ℕ} (M : RotationModel K) (κ : Rot K) (h : gradSq M κ = 0) :
    IsSCF M κ :=
  (gradSq_eq_zero_iff M κ).mp h

/-! ## First-order stationarity: local/global minima are SCF solutions -/

lemma sum_mul_coordDir {K : ℕ} (g : Rot K) (i : Fin K) :
    ∑ j, g j * coordDir i j = g i := by
  unfold coordDir
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma isLocalMin_line {K : ℕ} (M : RotationModel K) (κ v : Rot K)
    (hmin : IsLocalMin M.E κ) :
    IsLocalMin (fun s : ℝ => M.E (κ + s • v)) 0 := by
  have hcont : ContinuousAt (fun s : ℝ => κ + s • v) 0 := by
    have hc : Continuous (fun s : ℝ => κ + s • v) := by
      refine continuous_pi (fun i => ?_)
      change Continuous (fun s : ℝ => κ i + s * v i)
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt
  have hmin' : IsLocalMin M.E ((fun s : ℝ => κ + s • v) 0) := by
    simpa using hmin
  have hcomp : IsLocalMin (M.E ∘ (fun s : ℝ => κ + s • v)) 0 :=
    hmin'.comp_continuous (g := fun s : ℝ => κ + s • v) (b := 0) hcont
  convert hcomp using 1
  funext s
  rfl

lemma isLocalMax_line {K : ℕ} (M : RotationModel K) (κ v : Rot K)
    (hmax : IsLocalMax M.E κ) :
    IsLocalMax (fun s : ℝ => M.E (κ + s • v)) 0 := by
  have hcont : ContinuousAt (fun s : ℝ => κ + s • v) 0 := by
    have hc : Continuous (fun s : ℝ => κ + s • v) := by
      refine continuous_pi (fun i => ?_)
      change Continuous (fun s : ℝ => κ i + s * v i)
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt
  have hmax' : IsLocalMax M.E ((fun s : ℝ => κ + s • v) 0) := by
    simpa using hmax
  have hcomp : IsLocalMax (M.E ∘ (fun s : ℝ => κ + s • v)) 0 :=
    hmax'.comp_continuous (g := fun s : ℝ => κ + s • v) (b := 0) hcont
  convert hcomp using 1
  funext s
  rfl

theorem localMin_isSCF {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hmin : IsLocalMin M.E κ) : IsSCF M κ := by
  funext i
  show M.G κ i = 0
  have hline : IsLocalMin (fun s : ℝ => M.E (κ + s • coordDir i)) 0 :=
    isLocalMin_line M κ (coordDir i) hmin
  have hderiv : HasDerivAt (fun s : ℝ => M.E (κ + s • coordDir i)) (M.G κ i) 0 := by
    have h := M.hasLineDeriv κ (coordDir i) 0
    simpa [zero_smul, add_zero, sum_mul_coordDir] using h
  exact hline.hasDerivAt_eq_zero hderiv

theorem globalMin_isSCF {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsGlobalMin M κ) : IsSCF M κ := by
  have hloc : IsLocalMin M.E κ :=
    Filter.Eventually.of_forall (fun x => h x)
  exact localMin_isSCF M κ hloc

theorem localMin_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsLocalMin M.E κ) : gradSq M κ = 0 :=
  scf_gradSq_zero M κ (localMin_isSCF M κ h)

theorem globalMin_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsGlobalMin M κ) : gradSq M κ = 0 :=
  scf_gradSq_zero M κ (globalMin_isSCF M κ h)

/-! ## One-dimensional second-order sign lemmas -/

theorem not_localMin_of_second_deriv_neg {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hsecond : HasDerivAt φ' c 0) (h0 : φ' 0 = 0) (hc : c < 0) :
    ¬ IsLocalMin φ 0 := by
  intro hmin
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hsecond.tendsto_slope_zero_right
  have hmem : Set.Iio (c / 2) ∈ 𝓝 c := by
    apply isOpen_Iio.mem_nhds
    show c < c / 2
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ' (0 + t) - φ' 0) < c / 2 :=
    htend.eventually hmem
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * φ' t < c / 2 := by
    filter_upwards [hev] with t ht
    simpa [h0] using ht
  obtain ⟨ε, hε, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev'
  have hderivneg : ∀ t ∈ Set.Ioo (0 : ℝ) ε, φ' t < 0 := by
    intro t ht
    have hP : t⁻¹ * φ' t < c / 2 := hsub ht
    have htpos : 0 < t := ht.1
    have hhalf : c / 2 < 0 := by linarith
    have hcalc : φ' t = t * (t⁻¹ * φ' t) := by
      field_simp [ne_of_gt htpos]
    rw [hcalc]
    simpa using mul_lt_mul_of_pos_left (lt_trans hP hhalf) htpos
  have hanti : StrictAntiOn φ (Set.Icc (0 : ℝ) (ε / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (D := Set.Icc (0 : ℝ) (ε / 2))
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)).continuousOn
    · intro x _
      exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hderivneg x ⟨hx.1, by linarith [hx.2]⟩
  have hmin' : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 ≤ φ t :=
    hmin.filter_mono nhdsWithin_le_nhds
  have hevIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (ε / 2) :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨ε / 2, by linarith, subset_rfl⟩
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < φ 0 ∧ φ 0 ≤ φ t := by
    filter_upwards [hevIoo, hmin'] with t ht hle
    refine ⟨?_, hle⟩
    exact hanti ⟨le_rfl, by linarith [ht.2]⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
  obtain ⟨t, ht⟩ := hboth.exists
  exact absurd ht.2 (not_le.mpr ht.1)

theorem not_localMax_of_second_deriv_pos {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hsecond : HasDerivAt φ' c 0) (h0 : φ' 0 = 0) (hc : 0 < c) :
    ¬ IsLocalMax φ 0 := by
  intro hmax
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hsecond.tendsto_slope_zero_right
  have hmem : Set.Ioi (c / 2) ∈ 𝓝 c := by
    apply isOpen_Ioi.mem_nhds
    show c / 2 < c
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < t⁻¹ • (φ' (0 + t) - φ' 0) :=
    htend.eventually hmem
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < t⁻¹ * φ' t := by
    filter_upwards [hev] with t ht
    simpa [h0] using ht
  obtain ⟨ε, hε, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev'
  have hderivpos : ∀ t ∈ Set.Ioo (0 : ℝ) ε, 0 < φ' t := by
    intro t ht
    have hP : c / 2 < t⁻¹ * φ' t := hsub ht
    have htpos : 0 < t := ht.1
    have hhalf : 0 < c / 2 := by linarith
    have hcalc : φ' t = t * (t⁻¹ * φ' t) := by
      field_simp [ne_of_gt htpos]
    rw [hcalc]
    exact mul_pos htpos (lt_trans hhalf hP)
  have hmono : StrictMonoOn φ (Set.Icc (0 : ℝ) (ε / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (D := Set.Icc (0 : ℝ) (ε / 2))
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)).continuousOn
    · intro x _
      exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hderivpos x ⟨hx.1, by linarith [hx.2]⟩
  have hmax' : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ≤ φ 0 :=
    hmax.filter_mono nhdsWithin_le_nhds
  have hevIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (ε / 2) :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨ε / 2, by linarith, subset_rfl⟩
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 < φ t ∧ φ t ≤ φ 0 := by
    filter_upwards [hevIoo, hmax'] with t ht hle
    refine ⟨?_, hle⟩
    exact hmono ⟨le_rfl, by linarith [ht.2]⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
  obtain ⟨t, ht⟩ := hboth.exists
  exact absurd ht.2 (not_le.mpr ht.1)

/-! ## Saddle SCF solutions are not extrema -/

theorem not_localMin_of_H_neg {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hneg : ∃ w : Rot K, M.H κ w < 0) :
    ¬ IsLocalMin M.E κ := by
  obtain ⟨w, hw⟩ := hneg
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.E (κ + s • w))
      (∑ i, M.G (κ + t • w) i * w i) t := fun t => M.hasLineDeriv κ w t
  have hsecond : HasDerivAt (fun t : ℝ => ∑ i, M.G (κ + t • w) i * w i) (M.H κ w) 0 := by
    have h := M.hasLineDeriv2 κ w 0
    simpa using h
  have h0 : (∑ i, M.G (κ + (0 : ℝ) • w) i * w i) = 0 := by
    simp only [zero_smul, add_zero]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [show M.G κ i = 0 from congrFun hscf i, zero_mul]
  exact fun hmin =>
    not_localMin_of_second_deriv_neg hderiv hsecond h0 hw (isLocalMin_line M κ w hmin)

theorem not_localMax_of_H_pos {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hpos : ∃ v : Rot K, 0 < M.H κ v) :
    ¬ IsLocalMax M.E κ := by
  obtain ⟨v, hv⟩ := hpos
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.E (κ + s • v))
      (∑ i, M.G (κ + t • v) i * v i) t := fun t => M.hasLineDeriv κ v t
  have hsecond : HasDerivAt (fun t : ℝ => ∑ i, M.G (κ + t • v) i * v i) (M.H κ v) 0 := by
    have h := M.hasLineDeriv2 κ v 0
    simpa using h
  have h0 : (∑ i, M.G (κ + (0 : ℝ) • v) i * v i) = 0 := by
    simp only [zero_smul, add_zero]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [show M.G κ i = 0 from congrFun hscf i, zero_mul]
  exact fun hmax =>
    not_localMax_of_second_deriv_pos hderiv hsecond h0 hv (isLocalMax_line M κ v hmax)

theorem saddle_not_extremum {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hs : IsSaddle M κ) :
    ¬ IsLocalMin M.E κ ∧ ¬ IsLocalMax M.E κ :=
  ⟨not_localMin_of_H_neg M κ hscf hs.2, not_localMax_of_H_pos M κ hscf hs.1⟩

/-! ## Saddle order is not universal -/

theorem saddle_order_not_universal : saddleOrderNotUniversalStatement := by
  constructor
  · refine ⟨saddleModel, 0, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    · refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · refine ⟨negModel, 0, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [negModel, quadModel, quadG]
    · refine ⟨coordDir 0, ?_⟩
      simp [negModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · intro v
      simp only [negModel, quadModel, quadH, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Composite result. -/
theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M κ
    exact gradSq_nonneg M κ
  · intro K M κ
    exact gradSq_eq_zero_iff M κ
  · intro K M κ h
    exact localMin_isSCF M κ h
  · intro K M κ h
    exact globalMin_isSCF M κ h
  · intro K M κ h
    exact localMin_gradSq_zero M κ h
  · intro K M κ h
    exact globalMin_gradSq_zero M κ h
  · intro K M κ hscf hneg
    exact not_localMin_of_H_neg M κ hscf hneg
  · intro K M κ hscf hpos
    exact not_localMax_of_H_pos M κ hscf hpos
  · intro K M κ hscf hs
    exact saddle_not_extremum M κ hscf hs
  · exact saddle_order_not_universal

/-! ## Concrete witness -/

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSCF minModel 0
    funext i
    fin_cases i
    simp [minModel, quadModel, quadG]
  · -- IsGlobalMin minModel 0
    intro κ
    simp [minModel, quadModel, quadE]
    positivity
  · -- gradSq minModel 0 = 0
    simp [gradSq, minModel, quadModel, quadG]
  · -- IsSCF saddleModel 0
    funext i
    fin_cases i <;> simp [saddleModel, quadModel, quadG]
  · -- IsSaddle saddleModel 0
    constructor
    · refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- not local min
    have hscf : IsSCF saddleModel 0 := by
      funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    have hneg : ∃ w : Rot 2, saddleModel.H 0 w < 0 := by
      refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    exact not_localMin_of_H_neg saddleModel 0 hscf hneg
  · -- not local max
    have hscf : IsSCF saddleModel 0 := by
      funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    have hpos : ∃ v : Rot 2, 0 < saddleModel.H 0 v := by
      refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    exact not_localMax_of_H_pos saddleModel 0 hscf hpos
  · -- gradSq saddleModel 0 = 0
    simp [gradSq, saddleModel, quadModel, quadG]
  · -- J-zero set of saddleModel is {0}
    intro κ
    constructor
    · intro h
      have hsum : κ 0 ^ 2 + κ 1 ^ 2 = 0 := by
        have h' := h
        simp only [gradSq, saddleModel, quadModel, quadG, Fin.sum_univ_two] at h'
        simpa using h'
      have h0 : κ 0 = 0 := by nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
      have h1 : κ 1 = 0 := by nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
      funext i
      fin_cases i <;> simp [h0, h1]
    · intro hk
      subst hk
      simp [gradSq, saddleModel, quadModel, quadG]
  · -- H saddleModel 0 (coordDir 0) = 1
    simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- H saddleModel 0 (coordDir 1) = -1
    simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- IsSCF negModel 0
    funext i
    fin_cases i <;> simp [negModel, quadModel, quadG]
  · -- gradSq negModel 0 = 0
    simp [gradSq, negModel, quadModel, quadG]
  · -- H negModel 0 ≤ 0
    intro v
    simp only [negModel, quadModel, quadH, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · -- ∃ w, H negModel 0 w < 0
    refine ⟨coordDir 0, ?_⟩
    simp [negModel, quadModel, quadH, coordDir, Fin.sum_univ_two]

end SGM
