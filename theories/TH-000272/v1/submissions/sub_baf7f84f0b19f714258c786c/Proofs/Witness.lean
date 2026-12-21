import Statements

/-!
# Sommerfeld free-electron gas: concrete witnesses and nontriviality checks
(TH-000272, SOMMERFELD)

This file instantiates the main theorem with the concrete positive parameters
`m = 1`, `ℏ = 1`, and `k_F = 1` (SI numerical values), giving exact
non-definitional consequences:

* `n = 1/(3π^2)` and `E_F = 1/2`;
* `∫_0^{1/2} g(ε)dε = 1/(3π^2)`;
* `g(1/2) = 1/π^2`, which also equals `3n/(2E_F)` for this instance;
* `g(1) > 0` and `g(-1) = 0`, showing that the density of states is not
  identically zero and has the band-bottom cutoff required by the card.

中文摘要：本文件取具体正参数 `m = 1`、`ℏ = 1`、`k_F = 1` 实例化主定理，
给出 `n = 1/(3π^2)`、`E_F = 1/2`、`∫_0^{1/2} g = 1/(3π^2)`、
`g(1/2) = 1/π^2`、`g(1) > 0` 与 `g(-1) = 0` 等精确的非定义展开推论，
用于非平凡性检查。
-/

namespace Sommerfeld

open MeasureTheory
open scoped Interval
open ChemLean.Kernel

noncomputable section

/-- The concrete instance `m = ℏ = k_F = 1` has Fermi energy `1/2`. -/
theorem witness_fermiEnergy : fermiEnergy 1 1 1 = 1 / 2 := by
  unfold fermiEnergy
  norm_num

/-- The concrete instance satisfies the card's integral and Fermi-surface
identities with exact values. -/
theorem witness_main_sommerfeld :
    (∫ ε in (0 : ℝ)..(1 / 2), densityOfStates 1 1 ε) =
      1 / (3 * Real.pi ^ 2) ∧
    densityOfStates 1 1 (1 / 2) = 1 / Real.pi ^ 2 := by
  have h := main_sommerfeld (m := 1) (hbar := 1) (kF := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hEF : fermiEnergy 1 1 1 = 1 / 2 := by
    unfold fermiEnergy
    norm_num
  have hn : numberDensityFromFermiWavevector 1 = 1 / (3 * Real.pi ^ 2) := by
    unfold numberDensityFromFermiWavevector
    norm_num
  have hint := h.2.2.2.1
  have hdos := h.2.2.2.2
  constructor
  · simpa [hEF, hn] using hint
  · rw [hEF, hn] at hdos
    have hcoef : 3 * (1 / (3 * Real.pi ^ 2)) / (2 * (1 / 2)) =
        1 / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [hcoef] at hdos
    exact hdos

/-- The spin-degenerate state count for the concrete box and Fermi
wavevector is positive. -/
theorem witness_stateCount_pos : 0 < fermiSphereStateCount 1 1 := by
  rw [fermiSphereStateCount_eq]
  positivity

/-- The concrete density of states is positive at a positive energy. -/
theorem witness_dos_pos : 0 < densityOfStates 1 1 1 :=
  densityOfStates_pos_of_pos (by norm_num) (by norm_num) (by norm_num)

/-- The concrete density of states vanishes below the band bottom. -/
theorem witness_dos_zero_below : densityOfStates 1 1 (-1) = 0 :=
  densityOfStates_eq_zero_of_neg (by norm_num)

/-- The concrete state-count density equals `n = 1/(3π^2)`. -/
theorem witness_stateDensity :
    fermiSphereStateCount 1 1 / 1 = 1 / (3 * Real.pi ^ 2) := by
  rw [fermiSphereStateCount_eq]
  norm_num

end

end Sommerfeld
