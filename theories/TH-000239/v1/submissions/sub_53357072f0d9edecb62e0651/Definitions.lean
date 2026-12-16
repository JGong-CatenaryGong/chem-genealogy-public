/-
  Definitions for TH-000239 (EXCIMERKIN): Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission.

  Irreversible two-state model with excited monomer population `N_M(t)` and
  excimer population `N_D(t)`, constant ground-state monomer concentration
  `[M]`, effective formation rate `kfM = k_f [M]`, monomer loss `kM`, excimer
  loss `kD`, and `Γ = k_M + k_f [M]`.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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
