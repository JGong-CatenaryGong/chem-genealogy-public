/-
  Main statements for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  The formalization covers the irreversible two-state population model with
  excited monomer `N_M`, excimer `N_D`, effective formation rate `kfM = k_f[M]`,
  monomer loss `kM`, excimer loss `kD`, and `Γ = k_M + k_f[M]`.
-/
import Proofs.Basic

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
