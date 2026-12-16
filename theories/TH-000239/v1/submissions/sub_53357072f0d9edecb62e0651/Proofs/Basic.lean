/-
  Proofs for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  Basic derivative lemmas, verification of the explicit solutions, uniqueness
  of the irreversible two-state ODE solution, the unique-maximum analysis via
  `t_max = ln(Γ/k_D)/(Γ - k_D)`, and the delayed-onset / initial-slope
  statements.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace EXCIMERKIN

/-! ## Derivative helpers for exponentials -/

lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(a * s)))
      (Real.exp (-(a * t)) * (-a)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(a * s)) (-a) t := by
    have h : HasDerivAt (fun s : ℝ => (-a) * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    convert h using 1
    ext s
    ring
  have hexp := (Real.hasDerivAt_exp (-(a * t))).comp t hlin
  convert hexp using 1
  ext s
  rfl

lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a * s))
      (Real.exp (a * t) * a) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hexp := (Real.hasDerivAt_exp (a * t)).comp t hlin
  convert hexp using 1
  ext s
  rfl

/-! ## Explicit candidate solutions satisfy the ODE and initial data -/

lemma hasDerivAt_monomerPopulation (N0 kM kfM t : ℝ) :
    HasDerivAt (monomerPopulation N0 kM kfM)
      (-(gamma kM kfM * monomerPopulation N0 kM kfM t)) t := by
  unfold monomerPopulation
  have h := (hasDerivAt_exp_neg_mul (gamma kM kfM) t).const_mul N0
  convert h using 1
  ring

lemma monomerPopulation_zero (N0 kM kfM : ℝ) :
    monomerPopulation N0 kM kfM 0 = N0 := by
  unfold monomerPopulation
  simp

lemma hasDerivAt_excimerPopulationNondeg (N0 kM kfM kD t : ℝ) :
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD)
      (N0 * kfM *
        (Real.exp (-(kD * t)) * (-kD) -
          Real.exp (-(gamma kM kfM * t)) * (-(gamma kM kfM))) /
        (gamma kM kfM - kD)) t := by
  unfold excimerPopulationNondeg
  have h1 := hasDerivAt_exp_neg_mul kD t
  have h2 := hasDerivAt_exp_neg_mul (gamma kM kfM) t
  have hsub := h1.sub h2
  have hmul := hsub.const_mul (N0 * kfM)
  have hdiv := hmul.div_const (gamma kM kfM - kD)
  convert hdiv using 1

lemma excimerPopulationNondeg_zero (N0 kM kfM kD : ℝ)
    (hne : gamma kM kfM - kD ≠ 0) :
    excimerPopulationNondeg N0 kM kfM kD 0 = 0 := by
  unfold excimerPopulationNondeg
  have h1 : Real.exp (-(kD * 0)) = 1 := by simp
  have h2 : Real.exp (-(gamma kM kfM * 0)) = 1 := by simp
  rw [h1, h2]
  field_simp [hne]
  ring

lemma hasDerivAt_excimerPopulationDeg (N0 kfM Γ t : ℝ) :
    HasDerivAt (excimerPopulationDeg N0 kfM Γ)
      (N0 * kfM * (Real.exp (-(Γ * t)) - Γ * t * Real.exp (-(Γ * t)))) t := by
  unfold excimerPopulationDeg
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hexp := hasDerivAt_exp_neg_mul Γ t
  have hprod := hid.mul hexp
  have hconst := hprod.const_mul (N0 * kfM)
  convert hconst using 1
  ring

lemma excimerPopulationDeg_zero (N0 kfM Γ : ℝ) :
    excimerPopulationDeg N0 kfM Γ 0 = 0 := by
  unfold excimerPopulationDeg
  simp

lemma monomer_and_nondegenerate_isSolution
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD) :
    IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationNondeg N0 kM kfM kD) := by
  refine ⟨?_, ?_, monomerPopulation_zero N0 kM kfM, ?_⟩
  · exact hasDerivAt_monomerPopulation N0 kM kfM
  · intro t
    have hder := hasDerivAt_excimerPopulationNondeg N0 kM kfM kD t
    have hΔ : gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hΓ
    convert hder using 1
    unfold monomerPopulation excimerPopulationNondeg
    field_simp [hΔ]
    ring
  · exact excimerPopulationNondeg_zero N0 kM kfM kD (sub_ne_zero.mpr hΓ)

lemma monomer_and_degenerate_isSolution
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM = kD) :
    IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationDeg N0 kfM (gamma kM kfM)) := by
  refine ⟨?_, ?_, monomerPopulation_zero N0 kM kfM, ?_⟩
  · exact hasDerivAt_monomerPopulation N0 kM kfM
  · intro t
    have hder := hasDerivAt_excimerPopulationDeg N0 kfM (gamma kM kfM) t
    have hkD : kD = gamma kM kfM := hΓ.symm
    convert hder using 1
    unfold monomerPopulation excimerPopulationDeg
    rw [hkD]
    ring
  · exact excimerPopulationDeg_zero N0 kfM (gamma kM kfM)


/-! ## Uniqueness of the two-state ODE solution -/

lemma monomer_solution_unique
    (N0 kM kfM : ℝ) (NM : ℝ → ℝ)
    (hODE : ∀ t : ℝ, HasDerivAt NM (-(gamma kM kfM * NM t)) t)
    (h0 : NM 0 = N0) :
    ∀ t : ℝ, NM t = monomerPopulation N0 kM kfM t := by
  intro t
  let F : ℝ → ℝ := fun s => Real.exp (gamma kM kfM * s) * NM s
  have hFderiv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h := (hasDerivAt_exp_mul (gamma kM kfM) s).mul (hODE s)
    convert h using 1
    ring
  have hFdiff : Differentiable ℝ F := fun s => (hFderiv s).differentiableAt
  have hFconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (𝕜 := ℝ) hFdiff (fun s => (hFderiv s).deriv) t 0
  have hF0 : F 0 = N0 := by
    dsimp [F]
    rw [h0]
    simp [Real.exp_zero]
  have hFt : Real.exp (gamma kM kfM * t) * NM t = N0 := by
    have hFtF : F t = N0 := hFconst.trans hF0
    simpa [F] using hFtF
  have hcancel : Real.exp (-(gamma kM kfM * t)) *
      Real.exp (gamma kM kfM * t) = 1 := by
    rw [← Real.exp_add]
    have hsum : -(gamma kM kfM * t) + gamma kM kfM * t = 0 := by ring
    rw [hsum, Real.exp_zero]
  calc NM t = (Real.exp (-(gamma kM kfM * t)) *
        Real.exp (gamma kM kfM * t)) * NM t := by
        rw [hcancel, one_mul]
    _ = Real.exp (-(gamma kM kfM * t)) *
          (Real.exp (gamma kM kfM * t) * NM t) := by ring
    _ = Real.exp (-(gamma kM kfM * t)) * N0 := by rw [hFt]
    _ = N0 * Real.exp (-(gamma kM kfM * t)) := by ring
    _ = monomerPopulation N0 kM kfM t := rfl

lemma excimer_solution_unique_nondegenerate
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD)
    (NM ND : ℝ → ℝ)
    (hSol : IsExcimerSolution N0 kM kfM kD NM ND) :
    ∀ t : ℝ, ND t = excimerPopulationNondeg N0 kM kfM kD t := by
  rcases hSol with ⟨hNM_ode, hND_ode, hNM0, hND0⟩
  have hNM_eq : ∀ t : ℝ, NM t = monomerPopulation N0 kM kfM t :=
    monomer_solution_unique N0 kM kfM NM hNM_ode hNM0
  have hcand : IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationNondeg N0 kM kfM kD) :=
    monomer_and_nondegenerate_isSolution N0 kM kfM kD hΓ
  rcases hcand with ⟨_, hNDcand_ode, _, hNDcand0⟩
  intro t
  let D : ℝ → ℝ := fun s => ND s - excimerPopulationNondeg N0 kM kfM kD s
  have hDderiv : ∀ s : ℝ, HasDerivAt D (-(kD * D s)) s := by
    intro s
    have hsub := (hND_ode s).sub (hNDcand_ode s)
    convert hsub using 1
    dsimp [D]
    rw [hNM_eq s]
    ring
  let G : ℝ → ℝ := fun s => Real.exp (kD * s) * D s
  have hGderiv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h := (hasDerivAt_exp_mul kD s).mul (hDderiv s)
    convert h using 1
    ring
  have hGdiff : Differentiable ℝ G := fun s => (hGderiv s).differentiableAt
  have hGconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (𝕜 := ℝ) hGdiff (fun s => (hGderiv s).deriv) t 0
  have hG0 : G 0 = 0 := by
    dsimp [G, D]
    rw [hND0, hNDcand0]
    simp
  have hGt : G t = 0 := by rw [hGconst, hG0]
  have hcancel : Real.exp (-(kD * t)) * Real.exp (kD * t) = 1 := by
    rw [← Real.exp_add]
    have hsum : -(kD * t) + kD * t = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hDzero : D t = 0 := by
    have hmul : Real.exp (-(kD * t)) * G t = 0 := by rw [hGt, mul_zero]
    dsimp [G] at hmul
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  dsimp [D] at hDzero
  linarith

lemma excimer_solution_unique_degenerate
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM = kD)
    (NM ND : ℝ → ℝ)
    (hSol : IsExcimerSolution N0 kM kfM kD NM ND) :
    ∀ t : ℝ, ND t = excimerPopulationDeg N0 kfM (gamma kM kfM) t := by
  rcases hSol with ⟨hNM_ode, hND_ode, hNM0, hND0⟩
  have hNM_eq : ∀ t : ℝ, NM t = monomerPopulation N0 kM kfM t :=
    monomer_solution_unique N0 kM kfM NM hNM_ode hNM0
  have hcand : IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationDeg N0 kfM (gamma kM kfM)) :=
    monomer_and_degenerate_isSolution N0 kM kfM kD hΓ
  rcases hcand with ⟨_, hNDcand_ode, _, hNDcand0⟩
  intro t
  let D : ℝ → ℝ := fun s =>
    ND s - excimerPopulationDeg N0 kfM (gamma kM kfM) s
  have hDderiv : ∀ s : ℝ, HasDerivAt D (-(kD * D s)) s := by
    intro s
    have hsub := (hND_ode s).sub (hNDcand_ode s)
    convert hsub using 1
    dsimp [D]
    rw [hNM_eq s]
    ring
  let G : ℝ → ℝ := fun s => Real.exp (kD * s) * D s
  have hGderiv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h := (hasDerivAt_exp_mul kD s).mul (hDderiv s)
    convert h using 1
    ring
  have hGdiff : Differentiable ℝ G := fun s => (hGderiv s).differentiableAt
  have hGconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (𝕜 := ℝ) hGdiff (fun s => (hGderiv s).deriv) t 0
  have hG0 : G 0 = 0 := by
    dsimp [G, D]
    rw [hND0, hNDcand0]
    simp
  have hGt : G t = 0 := by rw [hGconst, hG0]
  have hcancel : Real.exp (-(kD * t)) * Real.exp (kD * t) = 1 := by
    rw [← Real.exp_add]
    have hsum : -(kD * t) + kD * t = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hDzero : D t = 0 := by
    have hmul : Real.exp (-(kD * t)) * G t = 0 := by rw [hGt, mul_zero]
    dsimp [G] at hmul
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  dsimp [D] at hDzero
  linarith

/-! ## Peak time and unique maximum -/

lemma gamma_pos {kM kfM : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) :
    0 < gamma kM kfM := by
  unfold gamma
  linarith

lemma excimerPeakTime_pos
    {kM kfM kD : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    0 < excimerPeakTime kM kfM kD := by
  unfold excimerPeakTime
  have hΓpos : 0 < gamma kM kfM := gamma_pos hkM hkf
  have hratio_pos : 0 < gamma kM kfM / kD := div_pos hΓpos hkD
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hratio_lt : gamma kM kfM / kD < 1 := (div_lt_one hkD).mpr hlt
    have hlogneg : Real.log (gamma kM kfM / kD) < 0 :=
      Real.log_neg hratio_pos hratio_lt
    have hdenneg : gamma kM kfM - kD < 0 := by linarith
    exact div_pos_of_neg_of_neg hlogneg hdenneg
  · have hratio_gt : 1 < gamma kM kfM / kD := (one_lt_div hkD).mpr hgt
    have hlogpos : 0 < Real.log (gamma kM kfM / kD) := Real.log_pos hratio_gt
    have hdenpos : 0 < gamma kM kfM - kD := by linarith
    exact div_pos hlogpos hdenpos

lemma exp_delta_mul_peakTime
    {kM kfM kD : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    Real.exp ((gamma kM kfM - kD) * excimerPeakTime kM kfM kD) =
      gamma kM kfM / kD := by
  unfold excimerPeakTime
  have hΔ : gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hne
  have harg : (gamma kM kfM - kD) *
      (Real.log (gamma kM kfM / kD) / (gamma kM kfM - kD)) =
      Real.log (gamma kM kfM / kD) := by
    field_simp [hΔ]
  rw [harg]
  exact Real.exp_log (div_pos (gamma_pos hkM hkf) hkD)

lemma exp_delta_mul_sub_peakTime
    {kM kfM kD t : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    Real.exp ((gamma kM kfM - kD) * (t - excimerPeakTime kM kfM kD)) =
      (kD / gamma kM kfM) * Real.exp ((gamma kM kfM - kD) * t) := by
  have hΓne : gamma kM kfM ≠ 0 := ne_of_gt (gamma_pos hkM hkf)
  have hkDne : kD ≠ 0 := ne_of_gt hkD
  have hpeak := exp_delta_mul_peakTime hkM hkf hkD hne
  have hmul : Real.exp ((gamma kM kfM - kD) *
        (t - excimerPeakTime kM kfM kD)) *
      Real.exp ((gamma kM kfM - kD) * excimerPeakTime kM kfM kD) =
      Real.exp ((gamma kM kfM - kD) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpeak] at hmul
  calc Real.exp ((gamma kM kfM - kD) * (t - excimerPeakTime kM kfM kD))
      = (Real.exp ((gamma kM kfM - kD) *
            (t - excimerPeakTime kM kfM kD)) *
            (gamma kM kfM / kD)) * (kD / gamma kM kfM) := by
          field_simp [hΓne, hkDne]
    _ = Real.exp ((gamma kM kfM - kD) * t) * (kD / gamma kM kfM) := by
          rw [hmul]
    _ = (kD / gamma kM kfM) *
          Real.exp ((gamma kM kfM - kD) * t) := by ring

lemma peak_factor_identity
    {kM kfM kD t : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    gamma kM kfM * Real.exp (-(gamma kM kfM * t)) *
        (1 - Real.exp ((gamma kM kfM - kD) *
          (t - excimerPeakTime kM kfM kD)))
      = gamma kM kfM * Real.exp (-(gamma kM kfM * t)) -
        kD * Real.exp (-(kD * t)) := by
  have hshift := exp_delta_mul_sub_peakTime hkM hkf hkD hne (t := t)
  have hterm : gamma kM kfM * (Real.exp (-(gamma kM kfM * t)) *
      Real.exp ((gamma kM kfM - kD) * (t - excimerPeakTime kM kfM kD)))
      = kD * Real.exp (-(kD * t)) := by
    rw [hshift]
    have hexpcombine : Real.exp (-(gamma kM kfM * t)) *
        Real.exp ((gamma kM kfM - kD) * t) = Real.exp (-(kD * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hΓne : gamma kM kfM ≠ 0 := ne_of_gt (gamma_pos hkM hkf)
    calc gamma kM kfM * (Real.exp (-(gamma kM kfM * t)) *
          ((kD / gamma kM kfM) * Real.exp ((gamma kM kfM - kD) * t)))
        = (gamma kM kfM * (kD / gamma kM kfM)) *
            (Real.exp (-(gamma kM kfM * t)) *
              Real.exp ((gamma kM kfM - kD) * t)) := by ring
      _ = kD * Real.exp (-(kD * t)) := by
          rw [hexpcombine]
          field_simp [hΓne]
  calc gamma kM kfM * Real.exp (-(gamma kM kfM * t)) *
        (1 - Real.exp ((gamma kM kfM - kD) *
          (t - excimerPeakTime kM kfM kD)))
      = gamma kM kfM * Real.exp (-(gamma kM kfM * t)) -
          gamma kM kfM * (Real.exp (-(gamma kM kfM * t)) *
            Real.exp ((gamma kM kfM - kD) *
              (t - excimerPeakTime kM kfM kD))) := by ring
    _ = gamma kM kfM * Real.exp (-(gamma kM kfM * t)) -
          kD * Real.exp (-(kD * t)) := by rw [hterm]

lemma hasDerivAt_excimerPopulationNondeg_sign
    {N0 kM kfM kD t : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD)
      (N0 * kfM * Real.exp (-(gamma kM kfM * t)) * gamma kM kfM *
        ((1 - Real.exp ((gamma kM kfM - kD) *
          (t - excimerPeakTime kM kfM kD))) /
          (gamma kM kfM - kD))) t := by
  have hbase := hasDerivAt_excimerPopulationNondeg N0 kM kfM kD t
  have hfac := peak_factor_identity hkM hkf hkD hne (t := t)
  convert hbase using 1
  symm
  calc N0 * kfM *
        (Real.exp (-(kD * t)) * (-kD) -
          Real.exp (-(gamma kM kfM * t)) * (-(gamma kM kfM))) /
        (gamma kM kfM - kD)
      = N0 * kfM * (gamma kM kfM * Real.exp (-(gamma kM kfM * t)) -
          kD * Real.exp (-(kD * t))) / (gamma kM kfM - kD) := by ring
    _ = N0 * kfM * (gamma kM kfM * Real.exp (-(gamma kM kfM * t)) *
          (1 - Real.exp ((gamma kM kfM - kD) *
            (t - excimerPeakTime kM kfM kD)))) /
          (gamma kM kfM - kD) := by rw [← hfac]
    _ = N0 * kfM * Real.exp (-(gamma kM kfM * t)) * gamma kM kfM *
          ((1 - Real.exp ((gamma kM kfM - kD) *
            (t - excimerPeakTime kM kfM kD))) /
            (gamma kM kfM - kD)) := by ring

lemma one_sub_exp_mul_div_self_pos {Δ u : ℝ} (hΔ : Δ ≠ 0) (hu : u < 0) :
    0 < (1 - Real.exp (Δ * u)) / Δ := by
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · have hprod : 0 < Δ * u := mul_pos_of_neg_of_neg hneg hu
    have hgt : 1 < Real.exp (Δ * u) := by
      have := (Real.exp_lt_exp (x := 0) (y := Δ * u)).mpr hprod
      simpa [Real.exp_zero] using this
    have hnum : 1 - Real.exp (Δ * u) < 0 := by linarith
    exact div_pos_of_neg_of_neg hnum hneg
  · have hprod : Δ * u < 0 := mul_neg_of_pos_of_neg hpos hu
    have hlt : Real.exp (Δ * u) < 1 := by
      have := (Real.exp_lt_exp (x := Δ * u) (y := 0)).mpr hprod
      simpa [Real.exp_zero] using this
    have hnum : 0 < 1 - Real.exp (Δ * u) := by linarith
    exact div_pos hnum hpos

lemma one_sub_exp_mul_div_self_neg {Δ u : ℝ} (hΔ : Δ ≠ 0) (hu : 0 < u) :
    (1 - Real.exp (Δ * u)) / Δ < 0 := by
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · have hprod : Δ * u < 0 := mul_neg_of_neg_of_pos hneg hu
    have hlt : Real.exp (Δ * u) < 1 := by
      have := (Real.exp_lt_exp (x := Δ * u) (y := 0)).mpr hprod
      simpa [Real.exp_zero] using this
    have hnum : 0 < 1 - Real.exp (Δ * u) := by linarith
    exact div_neg_of_pos_of_neg hnum hneg
  · have hprod : 0 < Δ * u := mul_pos hpos hu
    have hgt : 1 < Real.exp (Δ * u) := by
      have := (Real.exp_lt_exp (x := 0) (y := Δ * u)).mpr hprod
      simpa [Real.exp_zero] using this
    have hnum : 1 - Real.exp (Δ * u) < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum hpos

lemma deriv_excimerPopulationNondeg_pos_of_lt
    {N0 kM kfM kD t : ℝ} (hN0 : 0 < N0) (hkM : 0 < kM)
    (hkf : 0 < kfM) (hkD : 0 < kD) (hne : gamma kM kfM ≠ kD)
    (ht : t < excimerPeakTime kM kfM kD) :
    0 < deriv (excimerPopulationNondeg N0 kM kfM kD) t := by
  have hder := hasDerivAt_excimerPopulationNondeg_sign
    (N0 := N0) hkM hkf hkD hne (t := t)
  rw [hder.deriv]
  have hΔ : gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hne
  have hfac : 0 < (1 - Real.exp ((gamma kM kfM - kD) *
      (t - excimerPeakTime kM kfM kD))) / (gamma kM kfM - kD) := by
    apply one_sub_exp_mul_div_self_pos hΔ
    linarith
  have hC : 0 < N0 * kfM := mul_pos hN0 hkf
  have hE : 0 < Real.exp (-(gamma kM kfM * t)) := Real.exp_pos _
  have hΓ : 0 < gamma kM kfM := gamma_pos hkM hkf
  exact mul_pos (mul_pos (mul_pos hC hE) hΓ) hfac

lemma deriv_excimerPopulationNondeg_neg_of_gt
    {N0 kM kfM kD t : ℝ} (hN0 : 0 < N0) (hkM : 0 < kM)
    (hkf : 0 < kfM) (hkD : 0 < kD) (hne : gamma kM kfM ≠ kD)
    (ht : excimerPeakTime kM kfM kD < t) :
    deriv (excimerPopulationNondeg N0 kM kfM kD) t < 0 := by
  have hder := hasDerivAt_excimerPopulationNondeg_sign
    (N0 := N0) hkM hkf hkD hne (t := t)
  rw [hder.deriv]
  have hΔ : gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hne
  have hfac : (1 - Real.exp ((gamma kM kfM - kD) *
      (t - excimerPeakTime kM kfM kD))) / (gamma kM kfM - kD) < 0 := by
    apply one_sub_exp_mul_div_self_neg hΔ
    linarith
  have hC : 0 < N0 * kfM := mul_pos hN0 hkf
  have hE : 0 < Real.exp (-(gamma kM kfM * t)) := Real.exp_pos _
  have hΓ : 0 < gamma kM kfM := gamma_pos hkM hkf
  have hpos : 0 < N0 * kfM * Real.exp (-(gamma kM kfM * t)) *
      gamma kM kfM := mul_pos (mul_pos hC hE) hΓ
  exact mul_neg_of_pos_of_neg hpos hfac

lemma hasDerivAt_excimerPopulationNondeg_at_peak
    {N0 kM kfM kD : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) 0
      (excimerPeakTime kM kfM kD) := by
  have hder := hasDerivAt_excimerPopulationNondeg_sign
    (N0 := N0) hkM hkf hkD hne (t := excimerPeakTime kM kfM kD)
  convert hder using 1
  simp

lemma hasUniqueMaximum_excimerPopulationNondeg
    {N0 kM kfM kD : ℝ} (hN0 : 0 < N0) (hkM : 0 < kM)
    (hkf : 0 < kfM) (hkD : 0 < kD) (hne : gamma kM kfM ≠ kD) :
    HasUniqueMaximum (excimerPopulationNondeg N0 kM kfM kD)
      (excimerPeakTime kM kfM kD) := by
  let f := excimerPopulationNondeg N0 kM kfM kD
  let tmax := excimerPeakTime kM kfM kD
  have hdiff : Differentiable ℝ f := fun t =>
    (hasDerivAt_excimerPopulationNondeg N0 kM kfM kD t).differentiableAt
  have hmono : StrictMonoOn f (Set.Iic tmax) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic tmax)
      hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Iic] at hx
    exact deriv_excimerPopulationNondeg_pos_of_lt hN0 hkM hkf hkD hne hx
  have hanti : StrictAntiOn f (Set.Ici tmax) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici tmax)
      hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    exact deriv_excimerPopulationNondeg_neg_of_gt hN0 hkM hkf hkD hne hx
  have htmax_iic : tmax ∈ Set.Iic tmax := Set.mem_Iic.mpr le_rfl
  have htmax_ici : tmax ∈ Set.Ici tmax := Set.mem_Ici.mpr le_rfl
  constructor
  · intro t
    rcases lt_trichotomy t tmax with hlt | heq | hgt
    · have ht : t ∈ Set.Iic tmax := Set.mem_Iic.mpr (le_of_lt hlt)
      exact le_of_lt (hmono ht htmax_iic hlt)
    · subst heq
      exact le_rfl
    · have ht : t ∈ Set.Ici tmax := Set.mem_Ici.mpr (le_of_lt hgt)
      exact le_of_lt (hanti htmax_ici ht hgt)
  · intro t ht
    rcases lt_trichotomy t tmax with hlt | heq | hgt
    · have htmem : t ∈ Set.Iic tmax := Set.mem_Iic.mpr (le_of_lt hlt)
      have := hmono htmem htmax_iic hlt
      linarith
    · exact heq
    · have htmem : t ∈ Set.Ici tmax := Set.mem_Ici.mpr (le_of_lt hgt)
      have := hanti htmax_ici htmem hgt
      linarith

/-! ## Delayed onset and positive initial slope -/

lemma hasDerivAt_excimerPopulationNondeg_zero
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD) :
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) (N0 * kfM) 0 := by
  have hder := hasDerivAt_excimerPopulationNondeg N0 kM kfM kD 0
  have hΔ : gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hΓ
  convert hder using 1
  have h1 : Real.exp (-(kD * 0)) = 1 := by simp
  have h2 : Real.exp (-(gamma kM kfM * 0)) = 1 := by simp
  rw [h1, h2]
  field_simp [hΔ]
  ring

lemma hasDerivAt_excimerPopulationDeg_zero
    (N0 kfM Γ : ℝ) :
    HasDerivAt (excimerPopulationDeg N0 kfM Γ) (N0 * kfM) 0 := by
  have hder := hasDerivAt_excimerPopulationDeg N0 kfM Γ 0
  convert hder using 1
  simp

lemma excimerPopulationNondeg_pos_of_pos
    {N0 kM kfM kD t : ℝ} (hN0 : 0 < N0) (hkM : 0 < kM)
    (hkf : 0 < kfM) (_hkD : 0 < kD) (hne : gamma kM kfM ≠ kD)
    (ht : 0 < t) :
    0 < excimerPopulationNondeg N0 kM kfM kD t := by
  unfold excimerPopulationNondeg
  have hC : 0 < N0 * kfM := mul_pos hN0 hkf
  have hΓ : 0 < gamma kM kfM := gamma_pos hkM hkf
  have hexp1 : 0 < Real.exp (-(kD * t)) := Real.exp_pos _
  have hexp2 : 0 < Real.exp (-(gamma kM kfM * t)) := Real.exp_pos _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hden : gamma kM kfM - kD < 0 := by linarith
    have hnum : Real.exp (-(kD * t)) - Real.exp (-(gamma kM kfM * t)) < 0 := by
      apply sub_neg.mpr
      apply (Real.exp_lt_exp (x := -(kD * t)) (y := -(gamma kM kfM * t))).mpr
      nlinarith
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hC hnum) hden
  · have hden : 0 < gamma kM kfM - kD := by linarith
    have hnum : 0 < Real.exp (-(kD * t)) - Real.exp (-(gamma kM kfM * t)) := by
      apply sub_pos.mpr
      apply (Real.exp_lt_exp (x := -(gamma kM kfM * t)) (y := -(kD * t))).mpr
      nlinarith
    exact div_pos (mul_pos hC hnum) hden

lemma excimerPopulationDeg_pos_of_pos
    {N0 kfM Γ t : ℝ} (hN0 : 0 < N0) (hkf : 0 < kfM) (ht : 0 < t) :
    0 < excimerPopulationDeg N0 kfM Γ t := by
  unfold excimerPopulationDeg
  exact mul_pos (mul_pos hN0 hkf)
    (mul_pos ht (Real.exp_pos _))

end EXCIMERKIN
