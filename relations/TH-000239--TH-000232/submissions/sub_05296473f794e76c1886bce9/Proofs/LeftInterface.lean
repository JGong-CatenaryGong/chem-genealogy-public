/-
# Interface copy of TH-000239 (version 1) — left
Source theory: Dynamic Excimer Formation and Delayed Long-Wavelength Emission / 动态激基缔合物形成与延迟长波发射
Accepted submission: `sub_53357072f0d9edecb62e0651`; repo path: `theories/TH-000239/v1/submissions/sub_53357072f0d9edecb62e0651`; repo commit: `a807ee1e7039fec15a5c38e3a5d4ef50459a9ac3`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/

import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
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
import Mathlib.Tactic.NormNum

/-! ### Copied verbatim from `Definitions.lean` -/

/-
  Definitions for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  Irreversible two-state model with excited monomer population `N_M(t)` and
  excimer population `N_D(t)`, constant ground-state monomer concentration
  `[M]`, effective formation rate `kfM = k_f [M]`, monomer loss `kM`, excimer
  loss `kD`, and `Γ = k_M + k_f [M]`.
-/
noncomputable section

namespace EXCIMERKIN

/-- Formation-enhanced monomer decay rate `Γ = k_M + k_f[M]`. -/
def gamma (kM kfM : ℝ) : ℝ := kM + kfM

/-- Explicit nondegenerate monomer solution `N_M(t) = N_0 exp(-Γ t)`. -/
def monomerPopulation (N0 kM kfM : ℝ) (t : ℝ) : ℝ :=
  N0 * Real.exp (-(gamma kM kfM * t))

/-- Explicit nondegenerate excimer population
    `N_D(t) = N_0 k_f[M] (exp(-k_D t) - exp(-Γ t))/(Γ - k_D)`. -/
def excimerPopulationNondeg (N0 kM kfM kD : ℝ) (t : ℝ) : ℝ :=
  N0 * kfM *
    (Real.exp (-(kD * t)) - Real.exp (-(gamma kM kfM * t))) /
    (gamma kM kfM - kD)

/-- Explicit degenerate excimer population at `Γ = k_D`:
    `N_D(t) = N_0 k_f[M] t exp(-Γ t)`. -/
def excimerPopulationDeg (N0 kfM Γ : ℝ) (t : ℝ) : ℝ :=
  N0 * kfM * (t * Real.exp (-(Γ * t)))

/-- Time of the unique maximum in the nondegenerate case:
    `t_max = ln(Γ/k_D)/(Γ - k_D)`. -/
def excimerPeakTime (kM kfM kD : ℝ) : ℝ :=
  Real.log (gamma kM kfM / kD) / (gamma kM kfM - kD)

/-- ODE and initial-data predicate for the irreversible two-state model:
    `N_M' = -(k_M + k_f[M]) N_M`, `N_D' = k_f[M] N_M - k_D N_D`,
    `N_M(0) = N_0`, `N_D(0) = 0`. -/
def IsExcimerSolution (N0 kM kfM kD : ℝ) (NM ND : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt NM (-(gamma kM kfM * NM t)) t) ∧
  (∀ t : ℝ, HasDerivAt ND (kfM * NM t - kD * ND t) t) ∧
  NM 0 = N0 ∧
  ND 0 = 0

/-- A function `f` has a unique global maximum at `tmax`. -/
def HasUniqueMaximum (f : ℝ → ℝ) (tmax : ℝ) : Prop :=
  (∀ t : ℝ, f t ≤ f tmax) ∧
  (∀ t : ℝ, f t = f tmax → t = tmax)

/-- Bundled nondegenerate dynamic-excimer statement: uniqueness of the ODE
    solution, existence of the explicit solution, positivity of `t_max`, the
    unique maximum at `t_max`, vanishing derivative at `t_max`, and the
    positive initial formation slope `N_D'(0) = N_0 k_f[M]`. -/
def ExcimerNondegStatement (N0 kM kfM kD : ℝ) : Prop :=
  (∀ NM ND : ℝ → ℝ, IsExcimerSolution N0 kM kfM kD NM ND →
      NM = monomerPopulation N0 kM kfM ∧
      ND = excimerPopulationNondeg N0 kM kfM kD) ∧
  IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
    (excimerPopulationNondeg N0 kM kfM kD) ∧
  0 < excimerPeakTime kM kfM kD ∧
  HasUniqueMaximum (excimerPopulationNondeg N0 kM kfM kD)
    (excimerPeakTime kM kfM kD) ∧
  HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) 0
    (excimerPeakTime kM kfM kD) ∧
  HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) (N0 * kfM) 0

/-- Bundled degenerate dynamic-excimer statement at `Γ = k_D`: uniqueness of
    the ODE solution, existence of the degenerate explicit solution, and the
    positive initial formation slope `N_D'(0) = N_0 k_f[M]`. -/
def ExcimerDegStatement (N0 kM kfM kD : ℝ) : Prop :=
  let Γ := gamma kM kfM
  (∀ NM ND : ℝ → ℝ, IsExcimerSolution N0 kM kfM kD NM ND →
      NM = monomerPopulation N0 kM kfM ∧
      ND = excimerPopulationDeg N0 kfM Γ) ∧
  IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
    (excimerPopulationDeg N0 kfM Γ) ∧
  HasDerivAt (excimerPopulationDeg N0 kfM Γ) (N0 * kfM) 0

/-- Unit and reference-state convention for the irreversible two-state
    dynamic-excimer population model. -/
def excimerConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "N_M, N_D, N_0, k_M, k_f[M], k_D, Γ, t"
  unit := "N_M, N_D, N_0 share one population unit (e.g. mol/L or number density); k_M, k_f[M], k_D, Γ in s⁻¹; t in s"
  reference := "homogeneous irreversible two-state dynamic-excimer model with constant ground-state monomer concentration [M]; no reverse dissociation, diffusion transients, spectral overlap or prompt dimer emission"

/-- Kernel `ConcentrationTrajectory` packaging of the excited-monomer
    population trajectory. -/
def monomerTrajectory (N0 kM kfM : ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := monomerPopulation N0 kM kfM
  convention := excimerConvention

/-- Kernel `ConcentrationTrajectory` packaging of the nondegenerate excimer
    population trajectory. -/
def excimerTrajectoryNondeg (N0 kM kfM kD : ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := excimerPopulationNondeg N0 kM kfM kD
  convention := excimerConvention

/-- Kernel `ConcentrationTrajectory` packaging of the degenerate excimer
    population trajectory. -/
def excimerTrajectoryDeg (N0 kfM Γ : ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := excimerPopulationDeg N0 kfM Γ
  convention := excimerConvention

end EXCIMERKIN

/-! ### Copied verbatim from `Proofs/Basic.lean` -/

/-
  Proofs for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  Basic derivative lemmas, verification of the explicit solutions, uniqueness
  of the irreversible two-state ODE solution, the unique-maximum analysis via
  `t_max = ln(Γ/k_D)/(Γ - k_D)`, and the delayed-onset / initial-slope
  statements.
-/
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

/-! ### Copied verbatim from `Statements.lean` -/

/-
  Main statements for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  The formalization covers the irreversible two-state population model with
  excited monomer `N_M`, excimer `N_D`, effective formation rate `kfM = k_f[M]`,
  monomer loss `kM`, excimer loss `kD`, and `Γ = k_M + k_f[M]`.
-/
noncomputable section

namespace EXCIMERKIN

/-! ## Explicit solutions and uniqueness -/

/-- Unique monomer solution of `N_M' = -(k_M + k_f[M]) N_M`, `N_M(0) = N_0`:
    `N_M(t) = N_0 exp(-Γ t)`. -/
theorem monomer_solution_formula (N0 kM kfM : ℝ) (NM : ℝ → ℝ)
    (hODE : ∀ t : ℝ, HasDerivAt NM (-(gamma kM kfM * NM t)) t)
    (h0 : NM 0 = N0) :
    ∀ t : ℝ, NM t = N0 * Real.exp (-(gamma kM kfM * t)) := by
  intro t
  simpa [monomerPopulation] using
    monomer_solution_unique N0 kM kfM NM hODE h0 t

/-- In the nondegenerate case `Γ ≠ k_D`, any solution of the irreversible
    two-state ODE system with `N_M(0) = N_0` and `N_D(0) = 0` equals the
    explicit exponential formulas. -/
theorem excimer_solution_nondegenerate
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD)
    (NM ND : ℝ → ℝ)
    (hSol : IsExcimerSolution N0 kM kfM kD NM ND) :
    NM = monomerPopulation N0 kM kfM ∧
    ND = excimerPopulationNondeg N0 kM kfM kD := by
  refine ⟨?_, ?_⟩
  · funext t
    exact monomer_solution_unique N0 kM kfM NM hSol.1 hSol.2.2.1 t
  · funext t
    exact excimer_solution_unique_nondegenerate N0 kM kfM kD hΓ NM ND hSol t

/-- In the degenerate case `Γ = k_D`, any solution of the two-state ODE system
    with the prescribed initial data equals the degenerate formula
    `N_D(t) = N_0 k_f[M] t exp(-Γ t)`. -/
theorem excimer_solution_degenerate
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM = kD)
    (NM ND : ℝ → ℝ)
    (hSol : IsExcimerSolution N0 kM kfM kD NM ND) :
    NM = monomerPopulation N0 kM kfM ∧
    ND = excimerPopulationDeg N0 kfM (gamma kM kfM) := by
  refine ⟨?_, ?_⟩
  · funext t
    exact monomer_solution_unique N0 kM kfM NM hSol.1 hSol.2.2.1 t
  · funext t
    exact excimer_solution_unique_degenerate N0 kM kfM kD hΓ NM ND hSol t

/-- Existence of the explicit nondegenerate solution. -/
theorem excimer_nondegenerate_solution_exists
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD) :
    IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationNondeg N0 kM kfM kD) :=
  monomer_and_nondegenerate_isSolution N0 kM kfM kD hΓ

/-- Existence of the explicit degenerate solution. -/
theorem excimer_degenerate_solution_exists
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM = kD) :
    IsExcimerSolution N0 kM kfM kD (monomerPopulation N0 kM kfM)
      (excimerPopulationDeg N0 kfM (gamma kM kfM)) :=
  monomer_and_degenerate_isSolution N0 kM kfM kD hΓ

/-! ## Peak time and unique maximum -/

/-- Positivity of `t_max = ln(Γ/k_D)/(Γ - k_D)` when `k_M, k_f[M], k_D > 0`
    and `Γ ≠ k_D`. -/
theorem excimer_peak_time_pos
    {kM kfM kD : ℝ} (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (hne : gamma kM kfM ≠ kD) :
    0 < excimerPeakTime kM kfM kD :=
  excimerPeakTime_pos hkM hkf hkD hne

/-- The nondegenerate excimer population has a unique global maximum at
    `t_max = ln(Γ/k_D)/(Γ - k_D)`, with vanishing derivative there. -/
theorem excimer_unique_maximum
    (N0 kM kfM kD : ℝ) (hN0 : 0 < N0) (hkM : 0 < kM) (hkf : 0 < kfM)
    (hkD : 0 < kD) (hne : gamma kM kfM ≠ kD) :
    0 < excimerPeakTime kM kfM kD ∧
    HasUniqueMaximum (excimerPopulationNondeg N0 kM kfM kD)
      (excimerPeakTime kM kfM kD) ∧
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) 0
      (excimerPeakTime kM kfM kD) := by
  refine ⟨excimerPeakTime_pos hkM hkf hkD hne, ?_, ?_⟩
  · exact hasUniqueMaximum_excimerPopulationNondeg hN0 hkM hkf hkD hne
  · exact hasDerivAt_excimerPopulationNondeg_at_peak hkM hkf hkD hne

/-! ## Delayed onset and strict positivity -/

/-- Nondegenerate delayed onset: the excimer population starts at zero and has
    positive initial slope `N_D'(0) = N_0 k_f[M]`. -/
theorem excimer_delayed_onset_nondegenerate
    (N0 kM kfM kD : ℝ) (hΓ : gamma kM kfM ≠ kD) :
    excimerPopulationNondeg N0 kM kfM kD 0 = 0 ∧
    HasDerivAt (excimerPopulationNondeg N0 kM kfM kD) (N0 * kfM) 0 := by
  refine ⟨?_, ?_⟩
  · exact excimerPopulationNondeg_zero N0 kM kfM kD (sub_ne_zero.mpr hΓ)
  · exact hasDerivAt_excimerPopulationNondeg_zero N0 kM kfM kD hΓ

/-- Degenerate delayed onset: the excimer population starts at zero and has
    positive initial slope `N_D'(0) = N_0 k_f[M]`. -/
theorem excimer_delayed_onset_degenerate
    (N0 kfM Γ : ℝ) :
    excimerPopulationDeg N0 kfM Γ 0 = 0 ∧
    HasDerivAt (excimerPopulationDeg N0 kfM Γ) (N0 * kfM) 0 := by
  refine ⟨?_, ?_⟩
  · exact excimerPopulationDeg_zero N0 kfM Γ
  · exact hasDerivAt_excimerPopulationDeg_zero N0 kfM Γ

/-- The initial excimer formation slope is strictly positive when `N_0 > 0`
    and `k_f[M] > 0`. -/
theorem excimer_initial_slope_positive_nondegenerate
    {N0 kM kfM kD : ℝ} (hN0 : 0 < N0) (hkf : 0 < kfM)
    (hΓ : gamma kM kfM ≠ kD) :
    0 < deriv (excimerPopulationNondeg N0 kM kfM kD) 0 := by
  have hder := hasDerivAt_excimerPopulationNondeg_zero N0 kM kfM kD hΓ
  rw [hder.deriv]
  exact mul_pos hN0 hkf

/-- For `t > 0` the nondegenerate excimer population is strictly positive. -/
theorem excimer_population_positive_nondegenerate
    {N0 kM kfM kD t : ℝ} (hN0 : 0 < N0) (hkM : 0 < kM)
    (hkf : 0 < kfM) (hkD : 0 < kD) (hne : gamma kM kfM ≠ kD)
    (ht : 0 < t) :
    0 < excimerPopulationNondeg N0 kM kfM kD t :=
  excimerPopulationNondeg_pos_of_pos hN0 hkM hkf hkD hne ht

/-- For `t > 0` the degenerate excimer population is strictly positive. -/
theorem excimer_population_positive_degenerate
    {N0 kfM Γ t : ℝ} (hN0 : 0 < N0) (hkf : 0 < kfM) (ht : 0 < t) :
    0 < excimerPopulationDeg N0 kfM Γ t :=
  excimerPopulationDeg_pos_of_pos hN0 hkf ht

/-! ## Primary bundled theorem -/

/-- **Primary theorem.** Dynamic excimer formation and delayed long-wavelength
    emission for the irreversible two-state model.

    With `N_0 > 0`, `k_M > 0`, `k_f[M] > 0`, and `k_D > 0`:

    * If `Γ = k_M + k_f[M] ≠ k_D`, any solution of
      `N_M' = -(k_M + k_f[M]) N_M`, `N_D' = k_f[M] N_M - k_D N_D` with
      `N_M(0) = N_0`, `N_D(0) = 0` is uniquely
      `N_M(t) = N_0 exp(-Γ t)` and
      `N_D(t) = N_0 k_f[M] (exp(-k_D t) - exp(-Γ t))/(Γ - k_D)`; this
      explicit pair solves the ODE and initial data; `N_D(0) = 0` with
      `N_D'(0) = N_0 k_f[M] > 0`; and `N_D` has a unique maximum at
      `t_max = ln(Γ/k_D)/(Γ - k_D) > 0` where its derivative vanishes.
    * If `Γ = k_D`, any solution is uniquely
      `N_M(t) = N_0 exp(-Γ t)` and
      `N_D(t) = N_0 k_f[M] t exp(-Γ t)`; this explicit pair solves the ODE
      and initial data, and has `N_D(0) = 0`, `N_D'(0) = N_0 k_f[M] > 0`.

    Thus the long-wavelength excimer channel has a delayed formation phase
    rather than a prompt initial population. Reverse dissociation, diffusion
    transients, spectral overlap, and prompt dimer emission are outside this
    reduced model. -/
theorem dynamic_excimer_kinetics
    (N0 kM kfM kD : ℝ)
    (hN0 : 0 < N0) (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD) :
    (gamma kM kfM ≠ kD → ExcimerNondegStatement N0 kM kfM kD) ∧
    (gamma kM kfM = kD → ExcimerDegStatement N0 kM kfM kD) := by
  constructor
  · intro hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro NM ND hSol
      refine ⟨?_, ?_⟩
      · funext t
        exact monomer_solution_unique N0 kM kfM NM hSol.1 hSol.2.2.1 t
      · funext t
        exact excimer_solution_unique_nondegenerate N0 kM kfM kD hne NM ND hSol t
    · exact monomer_and_nondegenerate_isSolution N0 kM kfM kD hne
    · exact excimerPeakTime_pos hkM hkf hkD hne
    · exact hasUniqueMaximum_excimerPopulationNondeg hN0 hkM hkf hkD hne
    · exact hasDerivAt_excimerPopulationNondeg_at_peak hkM hkf hkD hne
    · exact hasDerivAt_excimerPopulationNondeg_zero N0 kM kfM kD hne
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · intro NM ND hSol
      refine ⟨?_, ?_⟩
      · funext t
        exact monomer_solution_unique N0 kM kfM NM hSol.1 hSol.2.2.1 t
      · funext t
        exact excimer_solution_unique_degenerate N0 kM kfM kD heq NM ND hSol t
    · exact monomer_and_degenerate_isSolution N0 kM kfM kD heq
    · exact hasDerivAt_excimerPopulationDeg_zero N0 kfM (gamma kM kfM)

end EXCIMERKIN

/-! ### Copied verbatim from `Proofs/Witness.lean` -/

/-
  Concrete non-vacuity and nontriviality witnesses for TH-000239
  (EXCIMERKIN).
-/
noncomputable section

namespace EXCIMERKIN

/-- Concrete positive parameters satisfying the nondegenerate hypothesis
    `Γ = 2 ≠ 1 = k_D`. -/
theorem witness_nondegenerate_parameters :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      gamma 1 1 ≠ 1 := by
  norm_num [gamma]

/-- Concrete positive parameters satisfying the degenerate hypothesis
    `Γ = 2 = k_D`. -/
theorem witness_degenerate_parameters :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      gamma 1 1 = 2 := by
  norm_num [gamma]

/-- The full bundled nondegenerate statement is instantiated by concrete
    parameters (`N_0 = 1`, `k_M = 1`, `k_f[M] = 1`, `k_D = 1`), showing
    non-vacuity and nonemptiness. -/
theorem witness_nondegenerate_statement_holds :
    ExcimerNondegStatement 1 1 1 1 := by
  exact (dynamic_excimer_kinetics 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num [gamma])

/-- The full bundled degenerate statement is instantiated by concrete
    parameters (`N_0 = 1`, `k_M = 1`, `k_f[M] = 1`, `k_D = 2`), showing
    non-vacuity and nonemptiness. -/
theorem witness_degenerate_statement_holds :
    ExcimerDegStatement 1 1 1 2 := by
  exact (dynamic_excimer_kinetics 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [gamma])

/-- The peak time for the witness parameters is `ln 2`, which is strictly
    positive. -/
theorem witness_peak_time :
    excimerPeakTime 1 1 1 = Real.log 2 ∧ 0 < excimerPeakTime 1 1 1 := by
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  have heq : excimerPeakTime 1 1 1 = Real.log 2 := by
    unfold excimerPeakTime
    rw [hg]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Real.log_pos (by norm_num)

/-- At the peak time `ln 2`, the nondegenerate excimer population takes the
    concrete non-definitional value `1/4`. -/
theorem witness_peak_value :
    excimerPopulationNondeg 1 1 1 1 (Real.log 2) = 1 / 4 := by
  unfold excimerPopulationNondeg
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  rw [hg]
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp1 : Real.exp (-(1 * Real.log 2)) = 1 / 2 := by
    rw [show -(1 * Real.log 2) = -Real.log 2 by ring]
    rw [Real.exp_neg, hlog]
    norm_num
  have hexp1' : Real.exp (-Real.log 2) = 1 / 2 := by
    simpa using hexp1
  have hexp2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring]
    rw [Real.exp_add, hexp1']
    norm_num
  rw [hexp1, hexp2]
  norm_num

/-- The peak value is nonzero, so the nondegenerate excimer population is
    not identically zero and exhibits a genuine formation phase. -/
theorem witness_peak_value_ne_zero :
    excimerPopulationNondeg 1 1 1 1 (Real.log 2) ≠ 0 := by
  rw [witness_peak_value]
  norm_num

/-- Degenerate witness value at `t = 1`: `N_D(1) = exp(-2)`. -/
theorem witness_degenerate_value :
    excimerPopulationDeg 1 1 (gamma 1 1) 1 = Real.exp (-2) := by
  unfold excimerPopulationDeg
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  rw [hg]
  norm_num

/-- Both nondegenerate and degenerate solutions have positive unit initial
    slope `N_D'(0) = 1` at the witness parameters. -/
theorem witness_delayed_slope :
    HasDerivAt (excimerPopulationNondeg 1 1 1 1) 1 0 ∧
    HasDerivAt (excimerPopulationDeg 1 1 (gamma 1 1)) 1 0 := by
  have hg : gamma 1 1 = 2 := by norm_num [gamma]
  constructor
  · have h := hasDerivAt_excimerPopulationNondeg_zero 1 1 1 1 (by rw [hg]; norm_num)
    simpa using h
  · have h := hasDerivAt_excimerPopulationDeg_zero 1 1 (gamma 1 1)
    simpa using h

/-- The witness population strictly increases from its zero initial value to
    its peak value `1/4`, confirming a nontrivial rise-and-decay shape. -/
theorem witness_strict_rise :
    excimerPopulationNondeg 1 1 1 1 0 <
      excimerPopulationNondeg 1 1 1 1 (Real.log 2) := by
  have hz : excimerPopulationNondeg 1 1 1 1 0 = 0 :=
    excimerPopulationNondeg_zero 1 1 1 1 (by norm_num [gamma])
  rw [hz, witness_peak_value]
  norm_num

end EXCIMERKIN

