import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units

/-!
Interface copy of left theory TH-000091 (version 3, submission sub_2200b49e0f4a5e0b5365297a).
Declarations and signatures are unchanged.
-/

/-!
# Rabi oscillations: definitions

Rotating-wave two-level model.  The Hamiltonian is written in units of `ħ`,
so that `rabiMatrix Δ Ω` represents `H / ħ = [[-Δ/2, Ω/2], [Ω/2, Δ/2]]`
with angular-frequency units for `Δ` and `Ω`.
-/

set_option maxHeartbeats 800000

namespace RABI

open Matrix

/-- The rotating-frame two-level Hamiltonian `H / ħ = !![-(Δ/2), Ω/2; Ω/2, Δ/2]`. -/
noncomputable def rabiMatrix (Delta Omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(Delta / 2), Omega / 2; Omega / 2, Delta / 2]

/-- Generalized Rabi frequency `Ω_R = √(Δ² + Ω²)`. -/
noncomputable def generalizedRabiFrequency (Delta Omega : ℝ) : ℝ :=
  Real.sqrt (Delta ^ 2 + Omega ^ 2)

/-- Maximum transfer amplitude `Ω² / (Δ² + Ω²)`. -/
noncomputable def transferAmplitude (Delta Omega : ℝ) : ℝ :=
  Omega ^ 2 / (Delta ^ 2 + Omega ^ 2)

/-- Excited-state probability `P_e(t) = (Ω²/(Δ²+Ω²)) sin²(Ω_R t / 2)`. -/
noncomputable def excitedProbability (Delta Omega t : ℝ) : ℝ :=
  transferAmplitude Delta Omega * Real.sin (generalizedRabiFrequency Delta Omega * t / 2) ^ 2

/-- The Rabi frequency is an angular frequency, measured in `Dimension.frequency`. -/
def rabiFrequencyDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.frequency

/-- Reading of the generalized Rabi frequency in hertz through the kernel unit system. -/
noncomputable def rabiFrequencyInHertz (Delta Omega : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.hertz
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.hertz
      (generalizedRabiFrequency Delta Omega))

/-- Exact resonance: zero detuning. -/
def atResonance (Delta : ℝ) : Prop := Delta = 0

end RABI


/-!
# Rabi oscillations: proofs

All results are proved inside the rotating-wave two-level model of `Definitions`.
-/

set_option maxHeartbeats 800000

namespace RABI

open Matrix

theorem generalizedRabiFrequency_nonneg (Delta Omega : ℝ) :
    0 ≤ generalizedRabiFrequency Delta Omega :=
  Real.sqrt_nonneg _

theorem generalizedRabiFrequency_sq (Delta Omega : ℝ) :
    generalizedRabiFrequency Delta Omega ^ 2 = Delta ^ 2 + Omega ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg Delta, sq_nonneg Omega])

theorem generalizedRabiFrequency_eq_zero_iff {Delta Omega : ℝ} :
    generalizedRabiFrequency Delta Omega = 0 ↔ Delta = 0 ∧ Omega = 0 := by
  constructor
  · intro h
    have hsq := generalizedRabiFrequency_sq Delta Omega
    rw [h] at hsq
    have hsum : Delta ^ 2 + Omega ^ 2 = 0 := by
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
      linarith
    have hD : Delta ^ 2 = 0 := by nlinarith [sq_nonneg Omega]
    have hO : Omega ^ 2 = 0 := by nlinarith [sq_nonneg Delta]
    exact ⟨(sq_eq_zero_iff).1 hD, (sq_eq_zero_iff).1 hO⟩
  · rintro ⟨rfl, rfl⟩
    rw [generalizedRabiFrequency]
    norm_num

/-- Characteristic polynomial of the rotating-frame Hamiltonian. -/
theorem characteristic_polynomial (Delta Omega lam : ℝ) :
    (rabiMatrix Delta Omega - lam • 1).det = lam ^ 2 - (Delta ^ 2 + Omega ^ 2) / 4 := by
  rw [Matrix.det_fin_two]
  simp [rabiMatrix, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Eigenvalues of the rotating-frame Hamiltonian are `±Ω_R/2`. -/
theorem eigenvalue_iff {Delta Omega lam : ℝ}
    (h : (rabiMatrix Delta Omega - lam • 1).det = 0) :
    lam = generalizedRabiFrequency Delta Omega / 2 ∨
      lam = -(generalizedRabiFrequency Delta Omega / 2) := by
  rw [characteristic_polynomial] at h
  have hsq : generalizedRabiFrequency Delta Omega ^ 2 = Delta ^ 2 + Omega ^ 2 :=
    generalizedRabiFrequency_sq Delta Omega
  have hlam : lam ^ 2 = (generalizedRabiFrequency Delta Omega / 2) ^ 2 := by
    rw [div_pow, hsq]
    linarith
  exact (sq_eq_sq_iff_eq_or_eq_neg).1 hlam

theorem transferAmplitude_nonneg {Delta Omega : ℝ} (h : 0 < Delta ^ 2 + Omega ^ 2) :
    0 ≤ transferAmplitude Delta Omega := by
  rw [transferAmplitude]
  exact div_nonneg (sq_nonneg Omega) (le_of_lt h)

theorem transferAmplitude_le_one {Delta Omega : ℝ} (h : 0 < Delta ^ 2 + Omega ^ 2) :
    transferAmplitude Delta Omega ≤ 1 := by
  rw [transferAmplitude, div_le_one h]
  nlinarith [sq_nonneg Delta]

/-- At resonance the transfer amplitude is one (complete inversion is possible). -/
theorem transferAmplitude_eq_one_iff {Delta Omega : ℝ} (hO : Omega ≠ 0) :
    transferAmplitude Delta Omega = 1 ↔ Delta = 0 := by
  have hpos : 0 < Delta ^ 2 + Omega ^ 2 := by
    have h2 : 0 < Omega ^ 2 := sq_pos_of_ne_zero hO
    nlinarith [sq_nonneg Delta]
  constructor
  · intro h
    rw [transferAmplitude] at h
    have hmul : Omega ^ 2 = Delta ^ 2 + Omega ^ 2 := by
      rw [div_eq_one_iff_eq (ne_of_gt hpos)] at h
      exact h
    have hD : Delta ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.1 hD
  · intro hD
    subst hD
    rw [transferAmplitude]
    have hzero : (0 : ℝ) ^ 2 + Omega ^ 2 = Omega ^ 2 := by ring
    rw [hzero]
    exact div_self (pow_ne_zero 2 hO)

/-- Detuning strictly reduces the maximum transfer below one. -/
theorem transferAmplitude_lt_one {Delta Omega : ℝ} (hO : Omega ≠ 0) (hD : Delta ≠ 0) :
    transferAmplitude Delta Omega < 1 := by
  have hpos : 0 < Delta ^ 2 + Omega ^ 2 := by
    have h2 : 0 < Omega ^ 2 := sq_pos_of_ne_zero hO
    nlinarith [sq_nonneg Delta]
  rw [transferAmplitude, div_lt_one hpos]
  nlinarith [sq_pos_of_ne_zero hD]

/-- Resonant excitation probability reduces to `sin²(Ω t / 2)`. -/
theorem resonant_probability {Omega t : ℝ} (hO : 0 < Omega) :
    excitedProbability 0 Omega t = Real.sin (Omega * t / 2) ^ 2 := by
  have hg : generalizedRabiFrequency 0 Omega = Omega := by
    rw [generalizedRabiFrequency,
      show (0 : ℝ) ^ 2 + Omega ^ 2 = Omega ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_pos hO]
  have ha : transferAmplitude 0 Omega = 1 := by
    rw [transferAmplitude]
    have hzero : (0 : ℝ) ^ 2 + Omega ^ 2 = Omega ^ 2 := by ring
    rw [hzero]
    exact div_self (pow_ne_zero 2 (ne_of_gt hO))
  rw [excitedProbability, hg, ha, one_mul]

/-- Complete population inversion at resonance at `Ω t = π`. -/
theorem resonant_peak {Omega : ℝ} (hO : 0 < Omega) :
    excitedProbability 0 Omega (Real.pi / Omega) = 1 := by
  rw [resonant_probability hO]
  have harg : Omega * (Real.pi / Omega) / 2 = Real.pi / 2 := by
    field_simp
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- The probability oscillates with period `2π/Ω_R`. -/
theorem period {Delta Omega t : ℝ} (hg : generalizedRabiFrequency Delta Omega ≠ 0) :
    excitedProbability Delta Omega (t + 2 * Real.pi / generalizedRabiFrequency Delta Omega) =
      excitedProbability Delta Omega t := by
  rw [excitedProbability, excitedProbability]
  have hshift : generalizedRabiFrequency Delta Omega *
      (t + 2 * Real.pi / generalizedRabiFrequency Delta Omega) / 2 =
      generalizedRabiFrequency Delta Omega * t / 2 + Real.pi := by
    field_simp
  rw [hshift, Real.sin_add_pi]
  ring

/-- Detuning increases the oscillation frequency. -/
theorem detuning_raises_frequency {Delta₁ Delta₂ Omega : ℝ} (h : |Delta₁| ≤ |Delta₂|) :
    generalizedRabiFrequency Delta₁ Omega ≤ generalizedRabiFrequency Delta₂ Omega := by
  apply Real.sqrt_le_sqrt
  have hsq : |Delta₁| ^ 2 ≤ |Delta₂| ^ 2 := by
    nlinarith [abs_nonneg Delta₁, abs_nonneg Delta₂, h]
  rw [sq_abs, sq_abs] at hsq
  linarith

/-- Strict detuning increase gives a strictly larger oscillation frequency. -/
theorem detuning_raises_frequency_strict {Delta₁ Delta₂ Omega : ℝ} (h : |Delta₁| < |Delta₂|) :
    generalizedRabiFrequency Delta₁ Omega < generalizedRabiFrequency Delta₂ Omega := by
  have hx : 0 ≤ Delta₁ ^ 2 + Omega ^ 2 := by nlinarith [sq_nonneg Delta₁, sq_nonneg Omega]
  apply Real.sqrt_lt_sqrt hx
  have hsq : |Delta₁| ^ 2 < |Delta₂| ^ 2 := by
    nlinarith [abs_nonneg Delta₁, abs_nonneg Delta₂, h]
  rw [sq_abs, sq_abs] at hsq
  linarith

/-- The kernel unit system reads the generalized Rabi frequency back unchanged. -/
theorem rabiFrequencyInHertz_eq (Delta Omega : ℝ) :
    rabiFrequencyInHertz Delta Omega = generalizedRabiFrequency Delta Omega := by
  rw [rabiFrequencyInHertz]
  exact ChemLean.Kernel.SIUnit.valueIn_ofValue _ _

/-- Nonempty witness: at `Ω = 1`, `Δ = 0` the transfer is complete and `P_e(π) = 1`. -/
theorem witness_resonance :
    transferAmplitude 0 1 = 1 ∧ excitedProbability 0 1 Real.pi = 1 := by
  constructor
  · rw [transferAmplitude]
    norm_num
  · rw [resonant_probability (by norm_num : (0 : ℝ) < 1)]
    have harg : (1 : ℝ) * Real.pi / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num

/-- Nonempty witness: at `Ω = 1`, `Δ = 1` the transfer is `1/2` and `Ω_R² = 2`. -/
theorem witness_detuned :
    transferAmplitude 1 1 = 1 / 2 ∧ generalizedRabiFrequency 1 1 ^ 2 = 2 := by
  constructor
  · rw [transferAmplitude]
    norm_num
  · rw [generalizedRabiFrequency_sq]
    norm_num

end RABI


/-!
# Rabi oscillations: bundled statement of the card
-/

set_option maxHeartbeats 800000

namespace RABI

/-- Bundled content of the theory card: the rotating-frame eigenvalues are `±Ω_R/2`,
the maximal transfer is bounded by one, the excited-state probability oscillates with
period `2π/Ω_R`, and at exact resonance complete inversion is reached at `Ω t = π`. -/
def Result (Delta Omega : ℝ) : Prop :=
  (∀ lam, (rabiMatrix Delta Omega - lam • 1).det = 0 →
      lam = generalizedRabiFrequency Delta Omega / 2 ∨
        lam = -(generalizedRabiFrequency Delta Omega / 2)) ∧
  (0 < Delta ^ 2 + Omega ^ 2 → transferAmplitude Delta Omega ≤ 1) ∧
  (generalizedRabiFrequency Delta Omega ≠ 0 → ∀ t,
      excitedProbability Delta Omega (t + 2 * Real.pi / generalizedRabiFrequency Delta Omega) =
        excitedProbability Delta Omega t) ∧
  (0 < Omega → excitedProbability 0 Omega (Real.pi / Omega) = 1)

/-- The bundled statement holds for every detuning and Rabi frequency. -/
theorem Result_proof (Delta Omega : ℝ) : Result Delta Omega := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam h
    exact eigenvalue_iff h
  · intro h
    exact transferAmplitude_le_one h
  · intro hg t
    exact period hg
  · intro hO
    exact resonant_peak hO

end RABI


/-!
# Rabi oscillations: entry module
-/

set_option maxHeartbeats 800000

namespace RABI

/-- Summary statement: the generalized Rabi frequency controls the spectrum, the
transfer bound, the oscillation period and the resonant complete inversion. -/
theorem theory_summary (Delta Omega : ℝ) : Result Delta Omega :=
  Result_proof Delta Omega

end RABI
