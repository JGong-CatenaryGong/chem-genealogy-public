/-
  Concrete non-vacuity and non-triviality witnesses for TH-000240 (FRENKEL2).

  The dipole vector `witnessDipole = (1, 0, 0)` has squared norm `1`; taking
  `E = 2`, `J = 3`, `kappa = 3` gives explicit numerical values for the
  Hamiltonian eigenvalues, bright/dark squared dipoles, and radiative rates.
-/
import Statements

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Concrete unit transition dipole along the first Cartesian axis. -/
def witnessDipole : Dipole := fun i => if i = 0 then 1 else 0

theorem witnessDipole_normSq : dipoleNormSq witnessDipole = 1 := by
  unfold dipoleNormSq dipoleDot witnessDipole
  simp

theorem witness_energy_values :
    plusEnergy 2 3 = 5 ∧ minusEnergy 2 3 = -1 := by
  unfold plusEnergy minusEnergy
  norm_num

theorem witness_eigenstate_equations : EigenstateEquations 2 3 :=
  eigenstate_equations 2 3

theorem witness_parallel_values :
    dipoleNormSq (muPlus witnessDipole witnessDipole) = 2 ∧
    dipoleNormSq (muMinus witnessDipole witnessDipole) = 0 := by
  have h := parallel_selection_rules witnessDipole
  simpa [ParallelSelection, witnessDipole_normSq] using h

theorem witness_antiparallel_values :
    dipoleNormSq (muPlus witnessDipole (-witnessDipole)) = 0 ∧
    dipoleNormSq (muMinus witnessDipole (-witnessDipole)) = 2 := by
  have h := antiparallel_selection_rules witnessDipole
  simpa [AntiparallelSelection, witnessDipole_normSq] using h

theorem witness_radiative_values :
    radiativeRate 3 (muPlus witnessDipole witnessDipole) = 6 ∧
    radiativeRate 3 (muMinus witnessDipole witnessDipole) = 0 ∧
    monomerRate 3 witnessDipole = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold radiativeRate
    rw [dipoleNormSq_muPlus_parallel, witnessDipole_normSq]
    norm_num
  · unfold radiativeRate
    rw [dipoleNormSq_muMinus_parallel]
    norm_num
  · unfold monomerRate
    rw [witnessDipole_normSq]
    norm_num

theorem witness_bright_dark_distinct :
    dipoleNormSq (muPlus witnessDipole witnessDipole) ≠
      dipoleNormSq (muMinus witnessDipole witnessDipole) := by
  rw [dipoleNormSq_muPlus_parallel, dipoleNormSq_muMinus_parallel, witnessDipole_normSq]
  norm_num

theorem witness_bright_positive :
    0 < radiativeRate 3 (muPlus witnessDipole witnessDipole) :=
  bright_channel_rate_positive 3 witnessDipole (by norm_num)
    (by rw [witnessDipole_normSq]; norm_num)

theorem witness_concrete_statement :
    FrenkelSelectionStatement 2 3 3 witnessDipole :=
  bright_dark_selection 2 3 3 witnessDipole

end FRENKEL2
