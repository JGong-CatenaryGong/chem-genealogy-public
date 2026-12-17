/-
# Interface copy of TH-000232 (version 1) — right
Source theory: Photon-Counting Quantum Yield of a Single Prompt Emitting State / 单一瞬时发光态的光子计数量子产率
Accepted submission: `sub_f0e9b14af6e063dd9a1c63b4`; repo path: `theories/TH-000232/v1/submissions/sub_f0e9b14af6e063dd9a1c63b4`; repo commit: `4923e38ae139d5ec9cde5d6a2577eaaee6a78a2b`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/

import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Units
import ChemLean.Kernel.Dimensions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! ### Copied verbatim from `Definitions.lean` -/

/-!
# Definitions for TH-000232: Photon-counting quantum yield of one prompt state

The local definitions describe a single homogeneous prompt emitting state with
population `N(t)`, initial population `N0`, radiative rate `kr` and total
nonradiative rate `knr`.  The total decay rate is `kr + knr`, the population
trajectory solves the first-order decay equation, the lifetime is the reciprocal
of the total decay rate, the photon count is the complete time integral of the
radiative flux, and the quantum yield is that count per initially excited state.
All quantities are real numbers; the shared kernel records `QuantityConvention`
and `SIUnit` metadata and exposes the population trajectory through
`ConcentrationTrajectory`.
-/

namespace PHOTONQY

noncomputable section

/-- Total decay rate `k = kr + knr` of the emitting state. -/
def totalRate (kr knr : ℝ) : ℝ := kr + knr

/-- Population trajectory `N(t) = N0 * exp(-(kr + knr) * t)`. -/
def population (N0 kr knr : ℝ) (t : ℝ) : ℝ :=
  N0 * Real.exp ((-(totalRate kr knr)) * t)

/-- Lifetime `τ = 1 / (kr + knr)`. -/
def lifetime (kr knr : ℝ) : ℝ := (totalRate kr knr)⁻¹

/-- Total radiative photon count `N_γ = ∫_0^∞ kr * N(t) dt`. -/
def photonCount (N0 kr knr : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), kr * population N0 kr knr t

/-- Quantum yield `Φ = N_γ / N_0` for the reference initial population `N0`. -/
def quantumYield (N0 kr knr : ℝ) : ℝ := photonCount N0 kr knr / N0

/-- Reconstructed radiative rate `kr = Φ / τ` from yield and lifetime. -/
def radiativeRateFromYield (Φ τ : ℝ) : ℝ := Φ / τ

/-- Reconstructed total nonradiative rate `knr = (1 - Φ) / τ`. -/
def nonradiativeRateFromYield (Φ τ : ℝ) : ℝ := (1 - Φ) / τ

/-- Unit and reference convention for the population trajectory. -/
def populationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "N(t)"
    unit := "count of excited states (dimensionless reference population)"
    reference := "single homogeneous prompt emitting state with N(0) = N0" }

/-- Unit and reference convention for the photon count. -/
def photonCountConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "N_γ"
    unit := "photon count, normalized by the same reference population as N0"
    reference := "ideal complete time integration over t ∈ [0, ∞) with no secondary excitation" }

/-- Unit and reference convention for the quantum yield. -/
def yieldConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "Φ"
    unit := "dimensionless"
    reference := "one initially excited state (N0 = 1) as the unit reference" }

/-- Kernel `SIUnit` record for the lifetime unit second. -/
def secondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.time :=
  ChemLean.Kernel.SIUnit.second

/-- Kernel `SIUnit` record for the rate-constant unit inverse second. -/
def inverseSecondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

/-- Kernel `SIUnit` record for a dimensionless count. -/
def countUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless :=
  { symbol := "1", toSI := 1, toSI_pos := by norm_num }

/-- The population trajectory exposed through the shared kernel interface
`ChemLean.Kernel.ConcentrationTrajectory`. -/
def populationTrajectory (N0 kr knr : ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := population N0 kr knr
  convention := populationConvention

end

end PHOTONQY

/-! ### Copied verbatim from `Statements.lean` -/

/-!
# Statements for TH-000232: photon-counting quantum yield

This file derives the lifetime, the exponential population trajectory, the
integral photon count, the photon-counting quantum yield, and the two rate
reconstructions from the single-state decay equation
`N'(t) = -(kr + knr) N(t)` with `N(0) = N0`.

The main theorem `PHOTONQY.quantumYield_from_population` collects the card's
identities.  The integral evaluation is a genuine improper-integral computation,
and the trajectory theorem proves uniqueness of the solution of the first-order
decay equation on the physical domain `t ≥ 0`.
-/

namespace PHOTONQY

noncomputable section

open MeasureTheory

/-! ## Positivity of the total decay rate and lifetime -/

theorem totalRate_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    0 < totalRate kr knr := by
  unfold totalRate
  exact add_pos_of_pos_of_nonneg hkr hknr

theorem lifetime_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    0 < lifetime kr knr := by
  unfold lifetime
  exact inv_pos.mpr (totalRate_pos hkr hknr)

/-! ## The decay equation and its unique solution -/

theorem population_zero (N0 kr knr : ℝ) :
    population N0 kr knr 0 = N0 := by
  simp [population]

/-- The population trajectory satisfies the card's decay equation
`N'(t) = -(kr + knr) N(t)`. -/
theorem population_hasDerivAt (N0 kr knr : ℝ) (t : ℝ) :
    HasDerivAt (population N0 kr knr) (-(kr + knr) * population N0 kr knr t) t := by
  have hlin : HasDerivAt (fun s : ℝ => (-(kr + knr)) * s) (-(kr + knr)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(kr + knr))
  have hexp : HasDerivAt (fun s : ℝ => Real.exp ((-(kr + knr)) * s))
      (Real.exp ((-(kr + knr)) * t) * (-(kr + knr))) t := hlin.exp
  have hfun : (fun s : ℝ => N0 * Real.exp ((-(kr + knr)) * s)) =
      population N0 kr knr := by
    funext s
    unfold population totalRate
    rfl
  rw [← hfun]
  have hmul := hexp.const_mul N0
  convert hmul using 1
  ring

/-- On the physical domain `t ≥ 0`, the card's trajectory is the unique solution
of the decay equation with initial value `N(0) = N0`. -/
theorem population_unique_nonneg {N0 kr knr : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (-(kr + knr) * f t) t)
    (h0 : f 0 = N0) :
    ∀ t, 0 ≤ t → f t = population N0 kr knr t := by
  intro t ht
  let g : ℝ → ℝ := fun s => f s * Real.exp ((kr + knr) * s)
  have hg_deriv : ∀ s, 0 ≤ s → HasDerivAt g 0 s := by
    intro s hs
    have hfs : HasDerivAt f (-(kr + knr) * f s) s := hf s hs
    have hexp : HasDerivAt (fun u : ℝ => Real.exp ((kr + knr) * u))
        (Real.exp ((kr + knr) * s) * (kr + knr)) s := by
      have hlin : HasDerivAt (fun u : ℝ => (kr + knr) * u) (kr + knr) s := by
        simpa using (hasDerivAt_id s).const_mul (kr + knr)
      simpa using hlin.exp
    have hmul' := hfs.mul hexp
    have hmul : HasDerivAt (fun u : ℝ => f u * Real.exp ((kr + knr) * u)) 0 s := by
      convert hmul' using 1
      ring
    simpa [g] using hmul
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) t) := by
    intro s hs
    exact (hg_deriv s hs.1).continuousAt.continuousWithinAt
  have hconst : ContinuousOn (fun _ : ℝ => N0) (Set.Icc (0 : ℝ) t) :=
    continuousOn_const
  have hsame : ∀ y ∈ Set.Icc (0 : ℝ) t, g y = N0 := by
    refine eq_of_has_deriv_right_eq (a := (0 : ℝ)) (b := t) (f := g)
      (g := fun _ : ℝ => N0) (f' := fun _ : ℝ => (0 : ℝ)) ?_ ?_ hcont hconst ?_
    · intro s hs
      exact (hg_deriv s hs.1).hasDerivWithinAt
    · intro s _hs
      exact (hasDerivAt_const s (N0 : ℝ)).hasDerivWithinAt
    · simp [g, h0]
  have hgt : g t = N0 := hsame t (Set.right_mem_Icc.mpr ht)
  have hft : f t * Real.exp ((kr + knr) * t) = N0 := by simpa [g] using hgt
  have hexp_mul : Real.exp ((kr + knr) * t) * Real.exp (-((kr + knr) * t)) = 1 := by
    rw [← Real.exp_add]
    have hzero : (kr + knr) * t + -((kr + knr) * t) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hft' : f t = N0 * Real.exp (-((kr + knr) * t)) := by
    calc
      f t = f t * 1 := by rw [mul_one]
      _ = f t * (Real.exp ((kr + knr) * t) * Real.exp (-((kr + knr) * t))) := by
            rw [hexp_mul]
      _ = (f t * Real.exp ((kr + knr) * t)) * Real.exp (-((kr + knr) * t)) := by ring
      _ = N0 * Real.exp (-((kr + knr) * t)) := by rw [hft]
  have htarget : N0 * Real.exp (-((kr + knr) * t)) = population N0 kr knr t := by
    unfold population totalRate
    have harg : -((kr + knr) * t) = (-(kr + knr)) * t := by ring
    rw [harg]
  calc
    f t = N0 * Real.exp (-((kr + knr) * t)) := hft'
    _ = population N0 kr knr t := htarget

theorem population_pos {N0 : ℝ} (hN0 : 0 < N0) (kr knr t : ℝ) :
    0 < population N0 kr knr t := by
  unfold population
  exact mul_pos hN0 (Real.exp_pos _)

/-! ## Integral photon count and quantum yield -/

/-- The total radiative photon count equals `N0 * kr / (kr + knr)`. -/
theorem photonCount_eq {N0 kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    photonCount N0 kr knr = N0 * kr / (kr + knr) := by
  have hk : 0 < kr + knr := totalRate_pos hkr hknr
  have hk' : -(kr + knr) < 0 := by linarith
  unfold photonCount
  have hfun : (fun t : ℝ => kr * population N0 kr knr t)
      = (fun t : ℝ => (kr * N0) * Real.exp ((-(kr + knr)) * t)) := by
    funext t
    unfold population totalRate
    ring
  calc
    (∫ t in Set.Ioi (0 : ℝ), kr * population N0 kr knr t)
        = ∫ t in Set.Ioi (0 : ℝ), (kr * N0) * Real.exp ((-(kr + knr)) * t) := by
          rw [hfun]
    _ = (kr * N0) * ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-(kr + knr)) * t) := by
          rw [integral_const_mul]
    _ = (kr * N0) * (- Real.exp ((-(kr + knr)) * 0) / (-(kr + knr))) := by
          rw [integral_exp_mul_Ioi hk' (0 : ℝ)]
    _ = N0 * kr / (kr + knr) := by
          simp only [mul_zero, Real.exp_zero]
          field_simp [ne_of_gt hk]

theorem photonCount_pos {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    0 < photonCount N0 kr knr := by
  rw [photonCount_eq hkr hknr]
  exact div_pos (mul_pos hN0 hkr) (totalRate_pos hkr hknr)

/-- The photon-counting quantum yield is the radiative fraction of the total
decay rate. -/
theorem quantumYield_eq_rateRatio {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    quantumYield N0 kr knr = kr / (kr + knr) := by
  unfold quantumYield
  rw [photonCount_eq hkr hknr]
  field_simp [ne_of_gt hN0]

/-- The quantum yield equals `kr * τ`. -/
theorem quantumYield_eq_rate_mul_lifetime {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    quantumYield N0 kr knr = kr * lifetime kr knr := by
  rw [quantumYield_eq_rateRatio hN0 hkr hknr, lifetime, totalRate, div_eq_mul_inv]

/-- The radiative rate is reconstructed as `kr = Φ / τ`. -/
theorem radiativeRate_from_yield {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    kr = radiativeRateFromYield (quantumYield N0 kr knr) (lifetime kr knr) := by
  have hk : kr + knr ≠ 0 := ne_of_gt (totalRate_pos hkr hknr)
  unfold radiativeRateFromYield
  rw [quantumYield_eq_rateRatio hN0 hkr hknr, lifetime, totalRate]
  field_simp [hk]

/-- The total nonradiative rate is reconstructed as `knr = (1 - Φ) / τ`. -/
theorem nonradiativeRate_from_yield {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    knr = nonradiativeRateFromYield (quantumYield N0 kr knr) (lifetime kr knr) := by
  have hk : kr + knr ≠ 0 := ne_of_gt (totalRate_pos hkr hknr)
  unfold nonradiativeRateFromYield
  rw [quantumYield_eq_rateRatio hN0 hkr hknr, lifetime, totalRate]
  field_simp [hk]
  ring

/-- With the reference of one initially excited state (`N0 = 1`), the quantum
yield is numerically the photon count. -/
theorem quantumYield_reference_one (kr knr : ℝ) :
    quantumYield 1 kr knr = photonCount 1 kr knr := by
  unfold quantumYield
  simp

/-! ## Main result -/

/-- Main theorem for TH-000232.  Under `N0 > 0`, `kr > 0` and `knr ≥ 0`, the
single-state model has the stated exponential population trajectory satisfying
the decay equation and the initial condition, the lifetime is
`τ = (kr + knr)⁻¹`, the photon count is `N_γ = N0 kr / (kr + knr)`, and the
quantum yield satisfies `Φ = kr / (kr + knr) = kr τ`, `kr = Φ / τ`, and
`knr = (1 - Φ) / τ`. -/
theorem quantumYield_from_population {N0 kr knr : ℝ}
    (hN0 : 0 < N0) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (∀ t, 0 ≤ t → population N0 kr knr t = N0 * Real.exp (-((kr + knr) * t))) ∧
    (∀ t, 0 ≤ t → HasDerivAt (population N0 kr knr)
        (-(kr + knr) * population N0 kr knr t) t) ∧
    population N0 kr knr 0 = N0 ∧
    lifetime kr knr = (kr + knr)⁻¹ ∧
    photonCount N0 kr knr = N0 * kr / (kr + knr) ∧
    quantumYield N0 kr knr = kr / (kr + knr) ∧
    quantumYield N0 kr knr = kr * lifetime kr knr ∧
    kr = (quantumYield N0 kr knr) / (lifetime kr knr) ∧
    knr = (1 - quantumYield N0 kr knr) / (lifetime kr knr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ht
    unfold population totalRate
    have harg : -((kr + knr) * t) = (-(kr + knr)) * t := by ring
    rw [harg]
  · intro t _ht
    exact population_hasDerivAt N0 kr knr t
  · exact population_zero N0 kr knr
  · rfl
  · exact photonCount_eq hkr hknr
  · exact quantumYield_eq_rateRatio hN0 hkr hknr
  · exact quantumYield_eq_rate_mul_lifetime hN0 hkr hknr
  · simpa [radiativeRateFromYield] using radiativeRate_from_yield hN0 hkr hknr
  · simpa [nonradiativeRateFromYield] using nonradiativeRate_from_yield hN0 hkr hknr

end

end PHOTONQY

/-! ### Copied verbatim from `Proofs/Examples.lean` -/

/-!
# Concrete witnesses for TH-000232

The numerical witness `N0 = 2`, `kr = 3`, `knr = 5` has total decay rate
`8`, lifetime `1/8`, photon count `3/4`, and quantum yield `3/8`.  The
two-channel product witness writes the same decay as a product of rates `3` and
`5`; the uniqueness theorem then identifies that product trajectory with the
single-state population trajectory.
-/

namespace PHOTONQY

noncomputable section

theorem witness_instance_exists :
    0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 ≤ (5 : ℝ) := by
  norm_num

theorem witness_parameters :
    totalRate 3 5 = 8 ∧ lifetime 3 5 = 1 / 8 ∧
    photonCount 2 3 5 = 3 / 4 ∧ quantumYield 2 3 5 = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold totalRate
    norm_num
  · unfold lifetime totalRate
    norm_num
  · rw [photonCount_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [quantumYield_eq_rateRatio (by norm_num) (by norm_num) (by norm_num)]
    norm_num

theorem witness_main_instantiation :
    photonCount 2 3 5 = 3 / 4 ∧
    quantumYield 2 3 5 = 3 / 8 ∧
    lifetime 3 5 = 1 / 8 ∧
    3 = quantumYield 2 3 5 / lifetime 3 5 ∧
    5 = (1 - quantumYield 2 3 5) / lifetime 3 5 := by
  obtain ⟨-, -, -, hlife, hphot, hqy, -, -, -⟩ :=
    quantumYield_from_population (N0 := 2) (kr := 3) (knr := 5)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hphot
    norm_num at h
    exact h
  · have h := hqy
    norm_num at h
    exact h
  · have h := hlife
    norm_num at h
    exact h
  · rw [hqy, hlife]
    norm_num
  · rw [hqy, hlife]
    norm_num

theorem witness_two_channel_product (t : ℝ) (ht : 0 ≤ t) :
    2 * (Real.exp (-3 * t) * Real.exp (-5 * t)) = population 2 3 5 t := by
  have hf : ∀ s, 0 ≤ s →
      HasDerivAt (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u)))
        (-(3 + 5) * (2 * (Real.exp (-3 * s) * Real.exp (-5 * s)))) s := by
    intro s _hs
    have hfpop : (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u))) =
        population 2 3 5 := by
      funext u
      unfold population totalRate
      rw [← Real.exp_add]
      have harg : (-3) * u + (-5) * u = (-(3 + 5)) * u := by ring
      rw [harg]
    have hfs_eq : 2 * (Real.exp (-3 * s) * Real.exp (-5 * s)) =
        population 2 3 5 s := congrFun hfpop s
    rw [hfpop]
    rw [hfs_eq]
    exact population_hasDerivAt 2 3 5 s
  have h0 : (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u))) 0 = 2 := by
    norm_num
  have h := population_unique_nonneg (kr := 3) (knr := 5) (N0 := 2) hf h0 t ht
  simpa using h

end

end PHOTONQY

