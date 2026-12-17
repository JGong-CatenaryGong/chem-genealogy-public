import Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

/-! ## Abstract two-channel balance -/

theorem common_invariant (P1 P2 R : MANLEY.Profile)
    (h : twoChannelBalance P1 P2 R) : ∀ a b : ℝ, P1 a + P2 a = P1 b + P2 b := by
  intro a b
  have hzero : ∀ z : ℝ, HasDerivAt (fun z : ℝ => P1 z + P2 z) 0 z := by
    intro z
    have hz : HasDerivAt (fun z : ℝ => P1 z + P2 z) (R z + -(R z)) z := (h z).1.add (h z).2
    convert hz using 1
    ring
  exact MANLEY.const_of_zero_slope (fun z : ℝ => P1 z + P2 z) hzero a b

/-! ## Rabi side: population exchange and its conservation -/

theorem rabi_exchange_deriv (Delta Omega t : ℝ) :
    HasDerivAt (fun s : ℝ => RABI.excitedProbability Delta Omega s)
      (rabiExchangeRate Delta Omega t) t := by
  set g : ℝ := RABI.generalizedRabiFrequency Delta Omega with hg
  set a : ℝ := RABI.transferAmplitude Delta Omega with ha
  have hlin : HasDerivAt (fun s : ℝ => g * s / 2) (g / 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => g * s) g t := by
      simpa using (hasDerivAt_id t).const_mul g
    have h2 : HasDerivAt (fun s : ℝ => g * s / 2) (g / 2) t := by
      simpa using h1.div_const 2
    exact h2
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (g * s / 2))
      (Real.cos (g * t / 2) * (g / 2)) t := hlin.sin
  have hsq : HasDerivAt (fun s : ℝ => Real.sin (g * s / 2) ^ 2)
      (2 * Real.sin (g * t / 2) * (Real.cos (g * t / 2) * (g / 2))) t := by
    have h := hsin.pow 2
    convert h using 1
    ring
  have hmain : HasDerivAt (fun s : ℝ => a * Real.sin (g * s / 2) ^ 2)
      (a * (2 * Real.sin (g * t / 2) * (Real.cos (g * t / 2) * (g / 2)))) t :=
    hsq.const_mul a
  have hderiv_eq : a * (2 * Real.sin (g * t / 2) * (Real.cos (g * t / 2) * (g / 2))) =
      rabiExchangeRate Delta Omega t := by
    unfold rabiExchangeRate
    rw [← ha, ← hg]
    have hsin2 : Real.sin (g * t) =
        2 * Real.sin (g * t / 2) * Real.cos (g * t / 2) := by
      have h := Real.sin_two_mul (g * t / 2)
      rw [show 2 * (g * t / 2) = g * t by ring] at h
      exact h
    rw [hsin2]
    ring
  rw [hderiv_eq] at hmain
  convert hmain using 1
  funext s
  unfold RABI.excitedProbability
  rw [ha, hg]

theorem rabi_balance (Delta Omega : ℝ) :
    twoChannelBalance (fun t => RABI.excitedProbability Delta Omega t)
      (fun t => groundProbability Delta Omega t)
      (fun t => rabiExchangeRate Delta Omega t) ∧
    (∀ t : ℝ, RABI.excitedProbability Delta Omega t + groundProbability Delta Omega t = 1) := by
  constructor
  · intro t
    have hexc := rabi_exchange_deriv Delta Omega t
    have hg : HasDerivAt (fun s : ℝ => groundProbability Delta Omega s)
        (-(rabiExchangeRate Delta Omega t)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub hexc
      convert h using 1
      · funext s
        simp [groundProbability]
      · ring
    exact ⟨hexc, hg⟩
  · intro t
    unfold groundProbability
    ring

/-! ## Manley–Rowe side: invariants and total-intensity conservation -/

theorem manley_balance (P1 P2 P3 R : MANLEY.Profile)
    (hMR : MANLEY.coupledWaveRelations P1 P2 P3 R) :
    ∀ z : ℝ, HasDerivAt (MANLEY.invSumF P1 P3) 0 z ∧
      HasDerivAt (MANLEY.invSumF P2 P3) 0 z ∧
      HasDerivAt (MANLEY.invDiffF P1 P2) 0 z := by
  intro z
  exact MANLEY.flux_invariant_slopes P1 P2 P3 R z (hMR z).1 (hMR z).2.1 (hMR z).2.2

theorem manley_invariants (P1 P2 P3 R : MANLEY.Profile)
    (hMR : MANLEY.coupledWaveRelations P1 P2 P3 R) :
    ∀ a b : ℝ, MANLEY.invSumF P1 P3 a = MANLEY.invSumF P1 P3 b ∧
      MANLEY.invSumF P2 P3 a = MANLEY.invSumF P2 P3 b ∧
      MANLEY.invDiffF P1 P2 a = MANLEY.invDiffF P1 P2 b := by
  intro a b
  exact ⟨MANLEY.flux_sum13_const P1 P2 P3 R hMR a b,
    MANLEY.flux_sum23_const P1 P2 P3 R hMR a b,
    MANLEY.flux_diff12_const P1 P2 P3 R hMR a b⟩

theorem manley_energy (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : MANLEY.Profile)
    (hMR : MANLEY.coupledWaveRelations P1 P2 P3 R) (hE : w3 = w1 + w2) (hh : hbar ≠ 0) :
    ∀ a b : ℝ,
      MANLEY.totalIntensity hbar w1 w2 w3 P1 P2 P3 a =
        MANLEY.totalIntensity hbar w1 w2 w3 P1 P2 P3 b :=
  MANLEY.total_intensity_const hbar w1 w2 w3 P1 P2 P3 R hMR hE hh

/-! ## Nontriviality of the exchange -/

theorem nontrivial_exchange : nontrivialExchangeStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := RABI.resonant_peak (Omega := 1) (by norm_num : (0 : ℝ) < 1)
    simpa using h
  · unfold RABI.excitedProbability
    simp
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · convert hasDerivAt_id z using 1
      funext s
      rfl
    · convert hasDerivAt_id z using 1
      funext s
      rfl
    · convert (hasDerivAt_id z).neg using 1
      funext s
      rfl
  · intro a b
    simp [MANLEY.invSumF]
  · norm_num

/-- Composite result. -/
theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact common_invariant
  · intro Delta Omega
    exact rabi_balance Delta Omega
  · intro P1 P2 P3 R hMR
    exact manley_balance P1 P2 P3 R hMR
  · intro P1 P2 P3 R hMR
    exact manley_invariants P1 P2 P3 R hMR
  · intro hbar w1 w2 w3 P1 P2 P3 R hMR hE hh
    exact manley_energy hbar w1 w2 w3 P1 P2 P3 R hMR hE hh
  · exact ⟨fun Delta Omega h => RABI.transferAmplitude_le_one h,
      fun Omega hO => RABI.resonant_peak hO⟩
  · intro Delta Omega t hg
    exact RABI.period (t := t) hg
  · exact nontrivial_exchange

/-- Concrete witness. -/
theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold groundProbability
    ring
  · unfold RABI.excitedProbability
    simp
  · simpa using RABI.resonant_peak (Omega := 1) (by norm_num : (0 : ℝ) < 1)
  · unfold RABI.transferAmplitude
    norm_num
  · intro a b
    simp [MANLEY.invSumF]

end ChemRelation
