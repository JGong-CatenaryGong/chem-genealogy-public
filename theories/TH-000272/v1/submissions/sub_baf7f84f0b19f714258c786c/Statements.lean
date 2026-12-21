import Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Sommerfeld free-electron Fermi sphere and density of states:
statements and proofs (TH-000272, SOMMERFELD)

This file proves the zero-temperature Sommerfeld relations of the theory card.
For a three-dimensional spin-1/2 free-electron gas with quadratic dispersion
`ε(k) = ℏ^2 |k|^2/(2m)`, the continuum `k`-space counting gives, with both
spin states and one state per `(2π)^3/V`,

`n = 2 * (4π/3) k_F^3 / (2π)^3 = k_F^3/(3π^2)`,

the Fermi energy is `E_F = ℏ^2 k_F^2/(2m) = ℏ^2 (3π^2 n)^(2/3)/(2m)`, and the
density of states per unit volume including both spins is

`g(ε) = (1/(2π^2)) (2m/ℏ^2)^(3/2) √ε` for `ε ≥ 0`, `g(ε) = 0` for `ε < 0`.

The main results are:

* `Sommerfeld.fermiSphereStateDensity_eq`: the spin-degenerate state count per
  unit volume equals `n = k_F^3/(3π^2)` when `N/V` is identified with the
  thermodynamic-limit state density.
* `Sommerfeld.fermiEnergy_eq_of_densityForm`: the Fermi energy in wavevector
  and density forms are equal.
* `Sommerfeld.integral_densityOfStates_eq_numberDensity`: the integrated
  density of states obeys `∫_0^{E_F} g(ε) dε = n`.
* `Sommerfeld.densityOfStates_at_fermiEnergy`: the card's identity
  `g(E_F) = 3n/(2E_F)`.
* `Sommerfeld.main_sommerfeld`: the conjunction of the density counting, the
  Fermi-energy forms, the integral normalization, and `g(E_F) = 3n/(2E_F)`.

The square-root density of states is also derived from the continuum state
count: `Sommerfeld.stateDensityUpToEnergy_eq_integratedDensityOfStates` proves
that counting states in the sphere `|k| ≤ √(2mε)/ℏ` gives
`(1/(3π^2))(2mε/ℏ^2)^(3/2)`, and
`Sommerfeld.hasDerivAt_integratedDensityOfStatesFormula` proves that its
derivative is `g(ε)`.  The identities use only the free quadratic dispersion
in the continuum thermodynamic limit; finite-size shell effects, lattice
periodicity, interactions, magnetic fields, and finite-temperature corrections
are outside the formalized scope.

中文摘要：本文件证明理论卡中零温三维自旋 1/2 自由电子气的 Sommerfeld 关系：
`k` 空间连续计数给出 `n = k_F^3/(3π^2)`；Fermi 能
`E_F = ℏ^2 k_F^2/(2m) = ℏ^2(3π^2 n)^(2/3)/(2m)`；包含两种自旋的单位体积
态密度 `g(ε)` 在 `ε ≥ 0` 时为 `(1/(2π^2))(2m/ℏ^2)^(3/2)√ε`，在 `ε < 0`
时为零。主定理包括态密度计数、Fermi 能两种形式、积分归一化
`∫_0^{E_F} g(ε)dε = n` 以及 `g(E_F)=3n/(2E_F)`。此外，工件还从连续 `k`
空间态计数推导平方根态密度，并证明其原函数的导数为 `g(ε)`。有限尺寸壳层
效应、晶格周期性、电子相互作用、磁场与有限温修正不在本文件范围内。
-/

namespace Sommerfeld

open MeasureTheory
open scoped Interval
open ChemLean.Kernel

noncomputable section

/-! ## Dimension checks -/

/-- The electron number density has SI dimension `m^-3`. -/
theorem numberDensityDimension_eq :
    numberDensityDimension = { L := -3 } := by
  decide

/-- The density of states per unit volume has SI dimension `J^-1 m^-3`. -/
theorem densityOfStatesDimension_eq :
    densityOfStatesDimension = { L := -5, M := -1, T := 2 } := by
  decide

/-! ## Fermi sphere occupation and quadratic dispersion -/

/-- Every wavevector inside the Fermi sphere is doubly occupied. -/
theorem groundStateOccupation_eq_spinDegeneracy {kF : ℝ} {k : Fin 3 → ℝ}
    (hk : inFermiSphere kF k) :
    groundStateOccupation kF k = spinDegeneracy := by
  unfold groundStateOccupation
  rw [ite_eq_left hk]

/-- Wavevectors outside the Fermi sphere are empty. -/
theorem groundStateOccupation_eq_zero_of_not_mem {kF : ℝ} {k : Fin 3 → ℝ}
    (hk : ¬ inFermiSphere kF k) :
    groundStateOccupation kF k = 0 := by
  unfold groundStateOccupation
  rw [ite_eq_right hk]

/-- The free quadratic dispersion is nonnegative for positive electron mass. -/
theorem dispersion_nonneg {m hbar : ℝ} (hm : 0 < m) (k : Fin 3 → ℝ) :
    0 ≤ dispersion m hbar k := by
  unfold dispersion wavevectorNormSq
  positivity

/-- The Fermi sphere is exactly the set of wavevectors with energy at most
the Fermi energy. -/
theorem inFermiSphere_iff_dispersion_le {m hbar kF : ℝ} (hm : 0 < m) (hh : 0 < hbar)
    (k : Fin 3 → ℝ) :
    inFermiSphere kF k ↔ dispersion m hbar k ≤ fermiEnergy m hbar kF := by
  unfold inFermiSphere dispersion fermiEnergy
  have hden : 0 < 2 * m := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  have hh2 : 0 < hbar ^ 2 := by positivity
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left h (le_of_lt hh2)
  · intro h
    exact le_of_mul_le_mul_left h hh2

/-- The Fermi energy is exactly the free-particle energy on the Fermi sphere. -/
theorem dispersion_eq_fermiEnergy_iff {m hbar kF : ℝ} (hm : 0 < m) (hh : 0 < hbar)
    (k : Fin 3 → ℝ) :
    dispersion m hbar k = fermiEnergy m hbar kF ↔ wavevectorNormSq k = kF ^ 2 := by
  unfold dispersion fermiEnergy
  constructor
  · intro h
    field_simp [ne_of_gt hm] at h
    exact h
  · intro h
    rw [h]

/-! ## Continuum k-space counting and the density relation -/

/-- The spin-degenerate continuum state count in the Fermi sphere:
`N = 2 (V/(2π)^3) (4π/3) k_F^3 = V k_F^3/(3π^2)`. -/
theorem fermiSphereStateCount_eq (V kF : ℝ) :
    fermiSphereStateCount V kF = V * kF ^ 3 / (3 * Real.pi ^ 2) := by
  unfold fermiSphereStateCount kSpaceStateDensity fermiSphereVolume spinDegeneracy
  field_simp [Real.pi_ne_zero]
  ring

/-- The state count per unit volume equals the density
`n = k_F^3/(3π^2)`. -/
theorem fermiSphereStateDensity_eq (V kF : ℝ) (hV : V ≠ 0) :
    fermiSphereStateCount V kF / V = numberDensityFromFermiWavevector kF := by
  rw [fermiSphereStateCount_eq]
  unfold numberDensityFromFermiWavevector
  field_simp [hV]

/-- The thermodynamic-limit number density determined by a positive Fermi
wavevector is positive. -/
theorem numberDensityFromFermiWavevector_pos {kF : ℝ} (hk : 0 < kF) :
    0 < numberDensityFromFermiWavevector kF := by
  unfold numberDensityFromFermiWavevector
  positivity

/-- The Fermi wavevector is positive for positive electron density. -/
theorem fermiWavevector_pos {n : ℝ} (hn : 0 < n) :
    0 < fermiWavevector n := by
  unfold fermiWavevector
  positivity

/-- The density-form Fermi wavevector inverts `n = k_F^3/(3π^2)`:
`(fermiWavevector n)^3 = 3π^2 n`. -/
theorem fermiWavevector_pow_three {n : ℝ} (hn : 0 < n) :
    (fermiWavevector n) ^ 3 = 3 * Real.pi ^ 2 * n := by
  unfold fermiWavevector
  have hbase : 0 ≤ 3 * Real.pi ^ 2 * n := by positivity
  calc
    ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ 3 =
        ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) :=
      (Real.rpow_natCast ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) 3).symm
    _ = (3 * Real.pi ^ 2 * n) ^ (((1 : ℝ) / 3) * 3) :=
      (Real.rpow_mul hbase ((1 : ℝ) / 3) (3 : ℝ)).symm
    _ = 3 * Real.pi ^ 2 * n := by norm_num

/-- The Fermi energy is positive for positive mass, `ℏ`, and `k_F`. -/
theorem fermiEnergy_pos {m hbar kF : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < kF) :
    0 < fermiEnergy m hbar kF := by
  unfold fermiEnergy
  positivity

/-- The Fermi energy in wavevector form equals its density form:
`ℏ^2 k_F^2/(2m) = ℏ^2 (3π^2 n)^(2/3)/(2m)` with `n = k_F^3/(3π^2)`. -/
theorem fermiEnergy_eq_of_densityForm {m hbar kF : ℝ} (hk : 0 ≤ kF) :
    fermiEnergy m hbar kF =
      fermiEnergyOfDensity m hbar (numberDensityFromFermiWavevector kF) := by
  unfold fermiEnergy fermiEnergyOfDensity numberDensityFromFermiWavevector
  have hpi : 0 < 3 * Real.pi ^ 2 := by positivity
  have harg : 3 * Real.pi ^ 2 * (kF ^ 3 / (3 * Real.pi ^ 2)) = kF ^ 3 := by
    field_simp [ne_of_gt hpi]
  rw [harg]
  have hpow : (kF ^ 3) ^ ((2 : ℝ) / 3) = kF ^ 2 := by
    have h3 : kF ^ (3 : ℝ) = kF ^ 3 := Real.rpow_natCast kF 3
    rw [← h3]
    rw [← Real.rpow_mul hk (3 : ℝ) ((2 : ℝ) / 3)]
    norm_num
  rw [hpow]

/-- The density-form Fermi energy, written with the Fermi wavevector
`k_F(n) = (3π^2 n)^(1/3)`, agrees with the wavevector form. -/
theorem fermiEnergyOfDensity_eq_fermiWavevector {m hbar n : ℝ} (hn : 0 ≤ n) :
    fermiEnergyOfDensity m hbar n =
      hbar ^ 2 * (fermiWavevector n) ^ 2 / (2 * m) := by
  unfold fermiEnergyOfDensity fermiWavevector
  have hbase : 0 ≤ 3 * Real.pi ^ 2 * n := by positivity
  have hsq : ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ 2 =
      (3 * Real.pi ^ 2 * n) ^ ((2 : ℝ) / 3) := by
    calc
      ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ 2 =
          ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) :=
        (Real.rpow_natCast ((3 * Real.pi ^ 2 * n) ^ ((1 : ℝ) / 3)) 2).symm
      _ = (3 * Real.pi ^ 2 * n) ^ (((1 : ℝ) / 3) * 2) :=
        (Real.rpow_mul hbase ((1 : ℝ) / 3) (2 : ℝ)).symm
      _ = (3 * Real.pi ^ 2 * n) ^ ((2 : ℝ) / 3) := by norm_num
  rw [hsq]

/-! ## Density of states -/

/-- The density of states vanishes below the free-particle band bottom. -/
theorem densityOfStates_eq_zero_of_neg {m hbar ε : ℝ} (hε : ε < 0) :
    densityOfStates m hbar ε = 0 := by
  unfold densityOfStates
  rw [ite_eq_right (not_le.mpr hε)]

/-- The density of states is nonnegative on the whole energy line. -/
theorem densityOfStates_nonneg {m hbar ε : ℝ} (hm : 0 < m) (hh : 0 < hbar) :
    0 ≤ densityOfStates m hbar ε := by
  unfold densityOfStates
  split_ifs with hε
  · positivity
  · exact le_refl 0

/-- The density of states is positive at every positive energy. -/
theorem densityOfStates_pos_of_pos {m hbar ε : ℝ} (hm : 0 < m) (hh : 0 < hbar)
    (hε : 0 < ε) :
    0 < densityOfStates m hbar ε := by
  unfold densityOfStates
  rw [ite_eq_left (le_of_lt hε)]
  have hA : 0 < (2 * m / hbar ^ 2) ^ ((3 : ℝ) / 2) := by positivity
  have hc : 0 < 1 / (2 * Real.pi ^ 2) := by positivity
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  exact mul_pos (mul_pos hc hA) hs

/-- The factored antiderivative form equals the closed integrated density of
states for nonnegative energies. -/
theorem integratedDensityOfStatesFormula_eq_closedForm {m hbar ε : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hε : 0 ≤ ε) :
    integratedDensityOfStatesFormula m hbar ε =
      (1 / (3 * Real.pi ^ 2)) * (2 * m * ε / hbar ^ 2) ^ ((3 : ℝ) / 2) := by
  unfold integratedDensityOfStatesFormula
  have hbase : 0 ≤ 2 * m / hbar ^ 2 := by positivity
  have hmul : 2 * m * ε / hbar ^ 2 = (2 * m / hbar ^ 2) * ε := by
    field_simp
  rw [hmul, Real.mul_rpow hbase hε]
  ring

/-- The piecewise integrated density of states equals the factored formula. -/
theorem integratedDensityOfStates_eq_formula {m hbar ε : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hε : 0 ≤ ε) :
    integratedDensityOfStates m hbar ε = integratedDensityOfStatesFormula m hbar ε := by
  unfold integratedDensityOfStates
  rw [ite_eq_left hε]
  exact (integratedDensityOfStatesFormula_eq_closedForm hm hh hε).symm

/-- The derivative of the integrated density of states formula is the
density of states at every nonnegative energy. -/
theorem hasDerivAt_integratedDensityOfStatesFormula {m hbar x : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hx : 0 ≤ x) :
    HasDerivAt (fun y => integratedDensityOfStatesFormula m hbar y)
      (densityOfStates m hbar x) x := by
  unfold integratedDensityOfStatesFormula densityOfStates
  have hpow : HasDerivAt (fun y : ℝ => y ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * x ^ (((3 : ℝ) / 2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have hc := HasDerivAt.const_mul
    ((1 / (3 * Real.pi ^ 2)) * (2 * m / hbar ^ 2) ^ ((3 : ℝ) / 2)) hpow
  rw [ite_eq_left hx]
  convert hc using 1
  rw [show ((3 : ℝ) / 2 - 1) = (1 : ℝ) / 2 by norm_num, Real.sqrt_eq_rpow]
  field_simp [Real.pi_ne_zero]

/-- Continuum `k`-space state counting agrees with the closed integrated
density of states: states with `|k| ≤ √(2mε)/ℏ` give
`(1/(3π^2))(2mε/ℏ^2)^(3/2)`. -/
theorem stateDensityUpToEnergy_eq_integratedDensityOfStates {m hbar ε : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hε : 0 ≤ ε) :
    stateDensityUpToEnergy m hbar ε = integratedDensityOfStates m hbar ε := by
  unfold stateDensityUpToEnergy integratedDensityOfStates kMaxFromEnergy spinDegeneracy
  rw [ite_eq_left hε, ite_eq_left hε]
  have hX : 0 ≤ 2 * m * ε := by positivity
  have hH : 0 < hbar := hh
  have hH2 : (hbar ^ 2) ^ ((3 : ℝ) / 2) = hbar ^ 3 := by
    have h2 : hbar ^ 2 = hbar ^ (2 : ℝ) := (Real.rpow_natCast hbar 2).symm
    calc
      (hbar ^ 2) ^ ((3 : ℝ) / 2) = (hbar ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by rw [h2]
      _ = hbar ^ ((2 : ℝ) * ((3 : ℝ) / 2)) :=
        (Real.rpow_mul (le_of_lt hh) (2 : ℝ) ((3 : ℝ) / 2)).symm
      _ = hbar ^ (3 : ℝ) := by norm_num
      _ = hbar ^ 3 := Real.rpow_natCast hbar 3
  have hsqrt : (Real.sqrt (2 * m * ε)) ^ 3 = (2 * m * ε) ^ ((3 : ℝ) / 2) := by
    calc
      (Real.sqrt (2 * m * ε)) ^ 3 =
          (Real.sqrt (2 * m * ε)) ^ (3 : ℝ) :=
        (Real.rpow_natCast (Real.sqrt (2 * m * ε)) 3).symm
      _ = ((2 * m * ε) ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (2 * m * ε) ^ (((1 : ℝ) / 2) * 3) :=
        (Real.rpow_mul hX ((1 : ℝ) / 2) (3 : ℝ)).symm
      _ = (2 * m * ε) ^ ((3 : ℝ) / 2) := by norm_num
  have hdivpow : (2 * m * ε / hbar ^ 2) ^ ((3 : ℝ) / 2) =
      (2 * m * ε) ^ ((3 : ℝ) / 2) / hbar ^ 3 := by
    rw [Real.div_rpow hX (sq_nonneg hbar) ((3 : ℝ) / 2), hH2]
  rw [hdivpow]
  field_simp [ne_of_gt hH]
  rw [hsqrt]
  field_simp [Real.pi_ne_zero]
  ring

/-- The integrated density of states at the Fermi energy equals the electron
number density. -/
theorem integratedDensityOfStates_fermiEnergy_eq_numberDensity {m hbar kF : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < kF) :
    integratedDensityOfStates m hbar (fermiEnergy m hbar kF) =
      numberDensityFromFermiWavevector kF := by
  have hEpos := fermiEnergy_pos hm hh hk
  unfold integratedDensityOfStates
  rw [ite_eq_left (le_of_lt hEpos)]
  unfold fermiEnergy numberDensityFromFermiWavevector
  have hmul : 2 * m * (hbar ^ 2 * kF ^ 2 / (2 * m)) / hbar ^ 2 = kF ^ 2 := by
    field_simp [ne_of_gt hm, ne_of_gt hh]
  rw [hmul]
  have hkpow : (kF ^ 2) ^ ((3 : ℝ) / 2) = kF ^ 3 := by
    have h2 : kF ^ 2 = kF ^ (2 : ℝ) := (Real.rpow_natCast kF 2).symm
    calc
      (kF ^ 2) ^ ((3 : ℝ) / 2) = (kF ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by rw [h2]
      _ = kF ^ ((2 : ℝ) * ((3 : ℝ) / 2)) :=
        (Real.rpow_mul hk.le (2 : ℝ) ((3 : ℝ) / 2)).symm
      _ = kF ^ (3 : ℝ) := by norm_num
      _ = kF ^ 3 := Real.rpow_natCast kF 3
  rw [hkpow]
  field_simp [Real.pi_ne_zero]

/-- For every positive energy, `g(ε) = 3 * ∫_0^ε g / (2ε)`, the local form
of the card's `g(E_F) = 3n/(2E_F)`. -/
theorem densityOfStates_eq_three_halves_integratedDensityOfStates {m hbar ε : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hε : 0 < ε) :
    densityOfStates m hbar ε =
      3 * integratedDensityOfStates m hbar ε / (2 * ε) := by
  unfold densityOfStates integratedDensityOfStates
  rw [ite_eq_left (le_of_lt hε), ite_eq_left (le_of_lt hε)]
  have hbase : 0 ≤ 2 * m / hbar ^ 2 := by positivity
  have hmul : 2 * m * ε / hbar ^ 2 = (2 * m / hbar ^ 2) * ε := by
    field_simp
  rw [hmul, Real.mul_rpow hbase (le_of_lt hε)]
  rw [Real.sqrt_eq_rpow]
  field_simp [ne_of_gt hε, Real.pi_ne_zero]
  rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]

/-- The card's Fermi-surface identity `g(E_F) = 3n/(2E_F)`. -/
theorem densityOfStates_at_fermiEnergy {m hbar kF : ℝ} (hm : 0 < m) (hh : 0 < hbar)
    (hk : 0 < kF) :
    densityOfStates m hbar (fermiEnergy m hbar kF) =
      3 * numberDensityFromFermiWavevector kF / (2 * fermiEnergy m hbar kF) := by
  have hE := fermiEnergy_pos hm hh hk
  rw [densityOfStates_eq_three_halves_integratedDensityOfStates hm hh hE]
  rw [integratedDensityOfStates_fermiEnergy_eq_numberDensity hm hh hk]

/-- The integral of the density of states from the band bottom to the Fermi
energy equals the electron number density. -/
theorem integral_densityOfStates_eq_integratedDensityOfStates {m hbar E : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hE : 0 ≤ E) :
    (∫ ε in (0 : ℝ)..E, densityOfStates m hbar ε) =
      integratedDensityOfStates m hbar E := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) E,
      HasDerivAt (fun y => integratedDensityOfStatesFormula m hbar y)
        (densityOfStates m hbar x) x := by
    intro x hx
    rw [Set.uIcc_of_le hE] at hx
    exact hasDerivAt_integratedDensityOfStatesFormula hm hh hx.1
  have hint : IntervalIntegrable (fun x => densityOfStates m hbar x) volume (0 : ℝ) E := by
    apply ContinuousOn.intervalIntegrable
    have hcont' : Continuous (fun x : ℝ =>
        (1 / (2 * Real.pi ^ 2)) * (2 * m / hbar ^ 2) ^ ((3 : ℝ) / 2) *
          Real.sqrt x) := by
      exact continuous_const.mul Real.continuous_sqrt
    refine hcont'.continuousOn.congr ?_
    intro x hx
    rw [Set.uIcc_of_le hE] at hx
    dsimp only
    unfold densityOfStates
    rw [ite_eq_left hx.1]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  have h0 : integratedDensityOfStatesFormula m hbar 0 = 0 := by
    unfold integratedDensityOfStatesFormula
    simp
  rw [h0, sub_zero]
  unfold integratedDensityOfStates
  rw [ite_eq_left hE]
  exact integratedDensityOfStatesFormula_eq_closedForm hm hh hE

/-- The card's integral normalization `∫_0^{E_F} g(ε)dε = n`. -/
theorem integral_densityOfStates_eq_numberDensity {m hbar kF : ℝ} (hm : 0 < m)
    (hh : 0 < hbar) (hk : 0 < kF) :
    (∫ ε in (0 : ℝ)..fermiEnergy m hbar kF, densityOfStates m hbar ε) =
      numberDensityFromFermiWavevector kF := by
  have hE := le_of_lt (fermiEnergy_pos hm hh hk)
  rw [integral_densityOfStates_eq_integratedDensityOfStates hm hh hE]
  exact integratedDensityOfStates_fermiEnergy_eq_numberDensity hm hh hk

/-- The main Sommerfeld statement: spin-degenerate state counting, the two
Fermi-energy forms, the integral normalization, and `g(E_F) = 3n/(2E_F)`. -/
theorem main_sommerfeld {m hbar kF : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < kF) :
    (∀ V : ℝ, V ≠ 0 → fermiSphereStateCount V kF / V =
      numberDensityFromFermiWavevector kF) ∧
    0 < fermiEnergy m hbar kF ∧
    fermiEnergy m hbar kF = fermiEnergyOfDensity m hbar
      (numberDensityFromFermiWavevector kF) ∧
    (∫ ε in (0 : ℝ)..fermiEnergy m hbar kF, densityOfStates m hbar ε) =
      numberDensityFromFermiWavevector kF ∧
    densityOfStates m hbar (fermiEnergy m hbar kF) =
      3 * numberDensityFromFermiWavevector kF /
        (2 * fermiEnergy m hbar kF) := by
  exact ⟨fun V hV => fermiSphereStateDensity_eq V kF hV,
    fermiEnergy_pos hm hh hk,
    fermiEnergy_eq_of_densityForm (le_of_lt hk),
    integral_densityOfStates_eq_numberDensity hm hh hk,
    densityOfStates_at_fermiEnergy hm hh hk⟩

end

end Sommerfeld
